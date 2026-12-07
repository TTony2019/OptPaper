import Mathlib
import Foundation.Convex.Subdifferential
import Foundation.Convex.ArgminExistence

open ERealFunction
open Filter Finset
open scoped Topology

private theorem inertial_summable_of_energy {e a : ℕ → ℝ}
    (he : ∀ n, 0 ≤ e n) (ha : ∀ n, 0 ≤ a n)
    (hstep : ∀ n, e (n + 1) + a n ≤ e n) : Summable a := by
  apply summable_of_sum_range_le ha (c := e 0)
  have h (n : ℕ) : e n + ∑ j ∈ range n, a j ≤ e 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      linarith [hstep n]
  exact fun n => by linarith [h n, he n]

private theorem inertial_energy_limit {e : ℕ → ℝ} (he : BddBelow (Set.range e))
    (hstep : ∀ n, e (n + 1) ≤ e n) : ∃ l : ℝ, Tendsto e atTop (𝓝 l) :=
  ⟨_, tendsto_atTop_ciInf (antitone_nat_of_succ_le hstep) he⟩

private theorem inertial_compensated_energy {e a : ℕ → ℝ}
    (he : ∀ n, 0 ≤ e n) (ha : ∀ n, 0 ≤ a n) (hsum : Summable a)
    (hstep : ∀ n, e (n + 1) ≤ e n + a n) :
    ∃ l : ℝ, Tendsto e atTop (𝓝 l) := by
  let p (n : ℕ) := ∑ j ∈ range n, a j
  let b (n : ℕ) := e n - p n
  obtain ⟨l, hl⟩ := inertial_energy_limit (e := b)
    ⟨-(∑' j, a j), by
      rintro _ ⟨n, rfl⟩
      change -(∑' j, a j) ≤ e n - p n
      have hp : p n ≤ ∑' j, a j := hsum.sum_le_tsum _ (fun j _ => ha j)
      linarith [he n]⟩ (fun n => by
    change e (n + 1) - p (n + 1) ≤ e n - p n
    have hp : p (n + 1) = p n + a n := sum_range_succ a n
    linarith [hstep n])
  refine ⟨l + ∑' j, a j, ?_⟩
  have hp : Tendsto p atTop (𝓝 (∑' j, a j)) := hsum.hasSum.tendsto_sum_nat
  convert hl.add hp using 1
  ext n
  exact (sub_add_cancel (e n) (p n)).symm

private theorem inertial_energy_limit_zero {e : ℕ → ℝ} {N : ℕ}
    (he : ∀ n, 0 ≤ e n)
    (hsum : Summable (fun n : ℕ => e n / ((n + N : ℕ) : ℝ)))
    {l : ℝ} (hl : Tendsto e atTop (𝓝 l)) : l = 0 := by
  have hl0 : 0 ≤ l := le_of_tendsto_of_tendsto' tendsto_const_nhds hl he
  by_contra hne
  have hpos : 0 < l / 2 := by linarith [lt_of_le_of_ne hl0 (Ne.symm hne)]
  have hlt : ∀ᶠ n in atTop, l / 2 < e n :=
    hl.eventually (lt_mem_nhds (show l / 2 < l by linarith))
  obtain ⟨M, hM⟩ := eventually_atTop.1 hlt
  have htail : Summable (fun n : ℕ => e (n + M) / ((n + M + N : ℕ) : ℝ)) :=
    (summable_nat_add_iff M).2 hsum
  have hscaled : Summable (fun n : ℕ => (l / 2) * ((n + M + N : ℕ) : ℝ)⁻¹) := by
    apply htail.of_nonneg_of_le
    · intro n
      positivity
    · intro n
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hM _ (by omega)).le (Nat.cast_nonneg _)
  have hh := hscaled.mul_left (l / 2)⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, Nat.add_assoc] at hh
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (M + N)).1 hh)

private theorem inertial_norm_mix {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p q : H) (a b : ℝ) (hab : a + b = 1) :
    a * ‖p‖^2 + b * ‖q‖^2 = ‖a • p + b • q‖^2 + a * b * ‖p - q‖^2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  nlinarith only [congrArg (fun t : ℝ => a * ‖p‖^2 * t) hab,
    congrArg (fun t : ℝ => b * ‖q‖^2 * t) hab]

/-- The proximal-gradient update lands in the effective domain of the penalty. -/
private theorem inertial_proximal_gradient_step_value_ne_top {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (g : H → Set.Ioi (⊥ : EReal)) (hg : g ∈ Γ₀(H)) (γ : PosReal) (u : H) :
    (g (scaledProximityOperator g hg γ u) : EReal) ≠ ⊤ := by
  obtain ⟨w, hw⟩ := (isProper_of_mem_gammaZero hg).2
  have hwtop : (g w : EReal) ≠ ⊤ :=
    ne_of_lt (by simpa [mem_dom_iff] using hw)
  have hsub := (mem_subdifferential_iff _ _ _).mp
    (scaledProximityOperator_residual_mem hg γ u) w
  change (↑(inner ℝ (w - scaledProximityOperator g hg γ u)
      ((γ : ℝ)⁻¹ • (u - scaledProximityOperator g hg γ u))) : EReal) +
      (g (scaledProximityOperator g hg γ u) : EReal) ≤ (g w : EReal) at hsub
  intro htop
  rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hsub
  exact hwtop (top_unique hsub)

private theorem inertial_line_hasDerivAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {gradient : H → H} (hgradient : ∀ x, HasGradientAt f (gradient x) x)
    (y d : H) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (y + r • d)) (inner ℝ (gradient (y + t • d)) d) t := by
  have hline : HasDerivAt (fun r : ℝ => y + r • d) d t := by
    simpa only [one_smul] using ((hasDerivAt_id t).smul_const d).const_add y
  simpa only [InnerProductSpace.toDual_apply_apply] using
    (hgradient (y + t • d)).hasFDerivAt.comp_hasDerivAt t hline

private theorem inertial_linearization_lower {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {gradient : H → H} (hgradient : ∀ x, HasGradientAt f (gradient x) x)
    (hconvex : ConvexOn ℝ Set.univ f) (y u : H) :
    f y + inner ℝ (gradient y) (u - y) ≤ f u := by
  let d := u - y
  have hconv : ConvexOn ℝ Set.univ (fun r : ℝ => f (y + r • d)) := by
    refine ⟨convex_univ, ?_⟩
    intro a _ b _ c e hc he hce
    have hline : y + (c • a + e • b) • d = c • (y + a • d) + e • (y + b • d) := by
      calc
        y + (c • a + e • b) • d = (c + e) • y + (c • a + e • b) • d := by rw [hce, one_smul]
        _ = c • (y + a • d) + e • (y + b • d) := by
          simp only [smul_eq_mul, add_smul, smul_add, smul_smul]
          abel
    change f (y + (c • a + e • b) • d) ≤ c • f (y + a • d) + e • f (y + b • d)
    rw [hline]
    exact hconvex.2 (Set.mem_univ (y + a • d)) (Set.mem_univ (y + b • d)) hc he hce
  have h := hconv.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    zero_lt_one (inertial_line_hasDerivAt hgradient y d 0)
  simp [slope_def_field, d] at h
  linarith

private theorem inertial_linearization_upper {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {gradient : H → H} {L : ℝ}
    (hgradient : ∀ x, HasGradientAt f (gradient x) x)
    (hgrad : ∀ u v, ‖gradient u - gradient v‖ ≤ L * ‖u - v‖) (y p : H) :
    f p ≤ f y + inner ℝ (gradient y) (p - y) + L / 2 * ‖p - y‖^2 := by
  let d := p - y
  let F := fun t : ℝ => f (y + t • d) - t * inner ℝ (gradient y) d -
    (L / 2 * ‖d‖^2) * t^2
  have hderiv (t : ℝ) : HasDerivAt F
      (inner ℝ (gradient (y + t • d) - gradient y) d - L * ‖d‖^2 * t) t := by
    have h := ((inertial_line_hasDerivAt hgradient y d t).sub
      ((hasDerivAt_id t).mul_const (inner ℝ (gradient y) d))).sub
      (((hasDerivAt_id t).pow 2).const_mul (L / 2 * ‖d‖^2))
    convert h using 1
    simp only [inner_sub_left, id_eq, one_mul, Nat.cast_ofNat]
    ring
  have hmono : AntitoneOn F (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht0 : 0 ≤ t := (interior_subset ht : t ∈ Set.Icc (0 : ℝ) 1).1
    have hbound := mul_le_mul_of_nonneg_right (hgrad (y + t • d) y) (norm_nonneg d)
    have hstep : y + t • d - y = t • d := by abel
    rw [hstep, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at hbound
    rw [(hderiv t).deriv]
    nlinarith [real_inner_le_norm (gradient (y + t • d) - gradient y) d]
  have h := hmono (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
    (by norm_num : (0 : ℝ) ≤ 1)
  dsimp [F, d] at h
  simp at h
  linarith

/-- The forward-backward step satisfies the objective descent estimate used in the
inertial energy argument. -/
private theorem inertial_proximal_gradient_descent {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (g : H → Set.Ioi (⊥ : EReal)) (hg : g ∈ Γ₀(H)) (γ : PosReal)
    (gradient : H → H) (L : ℝ) (hγL : (γ : ℝ) * L ≤ 1)
    (hconvex : ConvexOn ℝ Set.univ f) (hgradient : ∀ x, HasGradientAt f (gradient x) x)
    (hgrad : ∀ u v, ‖gradient u - gradient v‖ ≤ L * ‖u - v‖) (y u : H) :
    let p := scaledProximityOperator g hg γ (y - (γ : ℝ) • gradient y)
    (f p : EReal) + (g p : EReal) ≤ (f u : EReal) + (g u : EReal) +
      ((((γ : ℝ)⁻¹ / 2) * (‖y - u‖^2 - ‖p - u‖^2) : ℝ) : EReal) := by
  let p := scaledProximityOperator g hg γ (y - (γ : ℝ) • gradient y)
  let q := (γ : ℝ)⁻¹ • (y - p) - gradient y
  let b := ((γ : ℝ)⁻¹ / 2) * (‖y - u‖^2 - ‖p - u‖^2)
  have hsub : q ∈ subdifferential g p := by
    have h := scaledProximityOperator_residual_mem hg γ (y - (γ : ℝ) • gradient y)
    change (γ : ℝ)⁻¹ • ((y - (γ : ℝ) • gradient y) - p) ∈ subdifferential g p at h
    rw [show (y - (γ : ℝ) • gradient y) - p = (y - p) - (γ : ℝ) • gradient y by abel,
      smul_sub, smul_smul, inv_mul_cancel₀ γ.2.ne', one_smul] at h
    exact h
  have hsupport := (mem_subdifferential_iff g p q).mp hsub u
  have hupper := inertial_linearization_upper hgradient hgrad y p
  have hlower := inertial_linearization_lower hgradient hconvex y u
  have hL : L ≤ (γ : ℝ)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ γ.2]
    simpa [mul_comm] using hγL
  have hnorm : ‖y - u‖^2 = ‖y - p‖^2 - 2 * inner ℝ (y - p) (u - p) + ‖u - p‖^2 := by
    rw [show y - u = (y - p) - (u - p) by abel, norm_sub_sq_real]
  have hf : f p ≤ f u + b + inner ℝ (u - p) q := by
    dsimp [b, q]
    rw [hnorm, norm_sub_rev p u, inner_sub_right (u - p), real_inner_smul_right,
      real_inner_comm (y - p) (u - p)]
    rw [norm_sub_rev p y] at hupper
    have hsub' : u - y - (p - y) = u - p := by abel
    have hinner : inner ℝ (u - p) (gradient y) =
        inner ℝ (gradient y) (u - y) - inner ℝ (gradient y) (p - y) := by
      rw [real_inner_comm (gradient y) (u - p), ← inner_sub_right, hsub']
    nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg ‖y - p‖)]
  change (f p : EReal) + (g p : EReal) ≤ (f u : EReal) + (g u : EReal) + (b : EReal)
  calc
    (f p : EReal) + (g p : EReal) ≤ (↑(f u + b + inner ℝ (u - p) q) : EReal) + (g p : EReal) :=
      add_le_add_left (EReal.coe_le_coe_iff.mpr hf) _
    _ = (↑(f u + b) : EReal) + ((↑(inner ℝ (u - p) q) : EReal) + (g p : EReal)) := by
      rw [EReal.coe_add, add_assoc]
    _ ≤ (↑(f u + b) : EReal) + (g u : EReal) := add_le_add_right hsupport _
    _ = (f u : EReal) + (g u : EReal) + (b : EReal) := by
      rw [EReal.coe_add]
      ac_rfl

/-- The inertial proximal-gradient convergence result, with a nonempty solution set. -/
theorem inertial_proximal_gradient_convergence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (g : H → Set.Ioi (⊥ : EReal))
    (hg : g ∈ Γ₀(H)) (gradient : H → H) (z : ℕ → H) (α L : ℝ) (γ : PosReal)
    (hα : 3 < α) (hL : 0 ≤ L) (hγL : (γ : ℝ) * L ≤ 1)
    (hconvex_f : ConvexOn ℝ Set.univ f)
    (hgradient : ∀ x, HasGradientAt f (gradient x) x)
    (hgrad : ∀ u v, ‖gradient u - gradient v‖ ≤ L * ‖u - v‖)
    (hiter : ∀ k : ℕ, 0 < k →
      let y := z k + (1 - α / (k : ℝ)) • (z k - z (k - 1))
      z (k + 1) = scaledProximityOperator g hg γ (y - (γ : ℝ) • gradient y))
    (hmin : ∃ xstar, ∀ x, (f xstar : EReal) + (g xstar : EReal) ≤
      (f x : EReal) + (g x : EReal)) :
    ∃ xstar, (∀ x, (f xstar : EReal) + (g xstar : EReal) ≤
      (f x : EReal) + (g x : EReal)) ∧
      (∀ q : H →L[ℝ] ℝ, Filter.Tendsto (fun k => q (z k)) Filter.atTop (nhds (q xstar))) ∧
      Filter.Tendsto (fun k : ℕ => (k : ℝ)^2 *
        (((f (z k) : EReal) + (g (z k) : EReal)).toReal -
          ((f xstar : EReal) + (g xstar : EReal)).toReal)) Filter.atTop (nhds 0) := by
  have hfinite : ∀ k : ℕ, 2 ≤ k → (g (z k) : EReal) ≠ ⊤ := by
    intro k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hn : 0 < n := by omega
    rw [hiter n hn]
    exact inertial_proximal_gradient_step_value_ne_top g hg γ _
  have hdescent (k : ℕ) (hk : 0 < k) (u : H) :
      let y := z k + (1 - α / (k : ℝ)) • (z k - z (k - 1))
      (f (z (k + 1)) : EReal) + (g (z (k + 1)) : EReal) ≤
        (f u : EReal) + (g u : EReal) +
          ((((γ : ℝ)⁻¹ / 2) * (‖y - u‖^2 - ‖z (k + 1) - u‖^2) : ℝ) : EReal) := by
    rw [hiter k hk]
    exact inertial_proximal_gradient_descent f g hg γ gradient L hγL hconvex_f hgradient hgrad _ u
  let F (x : H) : EReal := (f x : EReal) + (g x : EReal)
  have hFreal (x : H) (hx : (g x : EReal) ≠ ⊤) : (↑(F x).toReal : EReal) = F x := by
    dsimp only [F]
    rw [← EReal.coe_toReal hx (ne_of_gt (g x).2), ← EReal.coe_add]
    exact EReal.coe_toReal (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
  have hminfinite (x : H) (hx : ∀ u, F x ≤ F u) : (g x : EReal) ≠ ⊤ := by
    intro htop
    have h := hx (z 2)
    change (↑(f x) : EReal) + (g x : EReal) ≤ F (z 2) at h
    rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), ← hFreal (z 2) (hfinite 2 le_rfl)] at h
    exact EReal.coe_ne_top _ (top_unique h)
  let c : ℝ := (γ : ℝ)⁻¹ / 2
  have hc : 0 < c := half_pos (inv_pos.mpr γ.2)
  let Y (k : ℕ) := z k + (1 - α / (k : ℝ)) • (z k - z (k - 1))
  have hreal (k : ℕ) (hk : 2 ≤ k) (u : H) (hu : (g u : EReal) ≠ ⊤) :
      (F (z (k + 1))).toReal ≤ (F u).toReal +
        c * (‖Y k - u‖^2 - ‖z (k + 1) - u‖^2) := by
    have h := hdescent k (by omega) u
    change F (z (k + 1)) ≤ F u +
      (↑(c * (‖Y k - u‖^2 - ‖z (k + 1) - u‖^2)) : EReal) at h
    rw [← hFreal _ (hfinite (k + 1) (by omega)), ← hFreal u hu, ← EReal.coe_add] at h
    exact EReal.coe_le_coe_iff.mp h
  let w (x : H) (k : ℕ) := (F (z k)).toReal - (F x).toReal
  have hw (x : H) (hx : ∀ u, F x ≤ F u) (k : ℕ) (hk : 2 ≤ k) : 0 ≤ w x k := by
    have h := hx (z k)
    rw [← hFreal x (hminfinite x hx), ← hFreal (z k) (hfinite k hk)] at h
    exact sub_nonneg.mpr (EReal.coe_le_coe_iff.mp h)
  let v (x : H) (k : ℕ) :=
    (α - 1) • (z k - x) + ((k : ℝ) - α) • (z k - z (k - 1))
  -- Compare the step with the current iterate and with a minimizer.
  let E (x : H) (k : ℕ) := ((k : ℝ) - 1)^2 * w x k + c * ‖v x k‖^2
  have henergy (x : H) (hx : ∀ u, F x ≤ F u) (k : ℕ)
      (hk : 2 ≤ k) (hkα : α - 1 ≤ (k : ℝ)) :
      E x (k + 1) + ((α - 3) * (k : ℝ) + 1) * w x k ≤ E x k := by
    have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    let B : ℝ := (α - 1) / (k : ℝ)
    let A : ℝ := 1 - B
    have hB : 0 ≤ B := div_nonneg (by linarith) hkR.le
    have hA : 0 ≤ A := sub_nonneg.mpr ((div_le_iff₀ hkR).2 (by simpa using hkα))
    have hAB : A + B = 1 := sub_add_cancel 1 B
    have hz := hreal k hk (z k) (hfinite k hk)
    have hx' := hreal k hk x (hminfinite x hx)
    let p := z (k + 1)
    let U := A • (Y k - z k) + B • (Y k - x)
    let V := A • (p - z k) + B • (p - x)
    have hmY := inertial_norm_mix (Y k - z k) (Y k - x) A B hAB
    have hmP := inertial_norm_mix (p - z k) (p - x) A B hAB
    rw [show (Y k - z k) - (Y k - x) = x - z k by abel] at hmY
    rw [show (p - z k) - (p - x) = x - z k by abel] at hmP
    have hweighted : w x (k + 1) ≤ A * w x k + c * (‖U‖^2 - ‖V‖^2) := by
      change A * ‖Y k - z k‖^2 + B * ‖Y k - x‖^2 =
        ‖U‖^2 + A * B * ‖x - z k‖^2 at hmY
      change A * ‖p - z k‖^2 + B * ‖p - x‖^2 =
        ‖V‖^2 + A * B * ‖x - z k‖^2 at hmP
      change (F p).toReal ≤ _ at hz hx'
      change (F p).toReal - (F x).toReal ≤
        A * ((F (z k)).toReal - (F x).toReal) + c * (‖U‖^2 - ‖V‖^2)
      linarith only [mul_le_mul_of_nonneg_left hz hA, mul_le_mul_of_nonneg_left hx' hB,
        congrArg (fun t : ℝ => t * (F p).toReal) hAB,
        congrArg (fun t : ℝ => t * (F x).toReal) hAB,
        congrArg (fun t : ℝ => c * t) hmY, congrArg (fun t : ℝ => c * t) hmP]
    have hU : (k : ℝ) • U = v x k := by
      dsimp [U, Y, v, A, B]
      match_scalars <;> field_simp [hkR.ne'] <;> ring
    have hV : (k : ℝ) • V = v x (k + 1) := by
      dsimp [V, v, p, A, B]
      rw [Nat.cast_add, Nat.cast_one]
      match_scalars <;> field_simp [hkR.ne'] <;> ring
    have hnormU : ‖v x k‖^2 = (k : ℝ)^2 * ‖U‖^2 := by
      rw [← hU, norm_smul, Real.norm_eq_abs, abs_of_pos hkR, mul_pow]
    have hnormV : ‖v x (k + 1)‖^2 = (k : ℝ)^2 * ‖V‖^2 := by
      rw [← hV, norm_smul, Real.norm_eq_abs, abs_of_pos hkR, mul_pow]
    have hAeq : (k : ℝ)^2 * A = (k : ℝ) * ((k : ℝ) - (α - 1)) := by
      dsimp [A, B]
      field_simp [hkR.ne']
    dsimp [E]
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, hnormU, hnormV]
    have h := mul_le_mul_of_nonneg_left hweighted (sq_nonneg (k : ℝ))
    rw [mul_add, ← mul_assoc ((k : ℝ)^2) A, hAeq] at h
    linarith only [h]
  obtain ⟨N, hN⟩ := exists_nat_gt (max α 2)
  have hNα : α ≤ (N : ℝ) := le_trans (le_max_left _ _) hN.le
  have hN2 : 2 ≤ N := by exact_mod_cast (le_trans (le_max_right α 2) hN.le)
  have ht2 (n : ℕ) : 2 ≤ n + N := by omega
  have htα (n : ℕ) : α ≤ ((n + N : ℕ) : ℝ) :=
    hNα.trans (Nat.cast_le.mpr (by omega))
  have hE0 (x : H) (hx : ∀ u, F x ≤ F u) (n : ℕ) : 0 ≤ E x (n + N) :=
    add_nonneg (mul_nonneg (sq_nonneg _) (hw x hx _ (ht2 n)))
      (mul_nonneg hc.le (sq_nonneg _))
  have hE (x : H) (hx : ∀ u, F x ≤ F u) (n : ℕ) :
      E x (n + 1 + N) + (α - 3) * (((n + N : ℕ) : ℝ) * w x (n + N)) ≤
        E x (n + N) := by
    have h := henergy x hx (n + N) (ht2 n) (by linarith [htα n])
    rw [show n + N + 1 = n + 1 + N by omega] at h
    linarith only [h, hw x hx _ (ht2 n)]
  have hsumw (x : H) (hx : ∀ u, F x ≤ F u) :
      Summable (fun n : ℕ => ((n + N : ℕ) : ℝ) * w x (n + N)) := by
    have hα3 : 0 < α - 3 := sub_pos.mpr hα
    have h := inertial_summable_of_energy (hE0 x hx)
      (fun n => mul_nonneg hα3.le (mul_nonneg (Nat.cast_nonneg _) (hw x hx _ (ht2 n))))
      (hE x hx)
    have hs := h.mul_left (α - 3)⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hα3.ne', one_mul] using hs
  let d (k : ℕ) := ‖z k - z (k - 1)‖^2
  -- The weighted objective gap controls the increases of this second energy.
  let S (x : H) (k : ℕ) := (k : ℝ)^2 * (w x k + c * d k)
  have hS0 (x : H) (hx : ∀ u, F x ≤ F u) (n : ℕ) : 0 ≤ S x (n + N) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (hw x hx _ (ht2 n))
      (mul_nonneg hc.le (sq_nonneg _)))
  have hS (x : H) (hx : ∀ u, F x ≤ F u) (n : ℕ) :
      S x (n + 1 + N) + c * (((n + N : ℕ) : ℝ) * d (n + N)) ≤
        S x (n + N) + 3 * (((n + N : ℕ) : ℝ) * w x (n + N)) := by
    let k := n + N
    let t : ℝ := k
    let β : ℝ := 1 - α / t
    have ht : 2 ≤ t := by
      dsimp only [t, k]
      exact_mod_cast ht2 n
    have htpos : 0 < t := by linarith
    have hβ : 0 ≤ β :=
      sub_nonneg.mpr ((div_le_iff₀ htpos).2 (by simpa only [one_mul] using htα n))
    have hy : Y k - z k = β • (z k - z (k - 1)) := by
      dsimp only [Y, β, t]
      abel
    have h := hreal k (ht2 n) (z k) (hfinite k (ht2 n))
    rw [hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ, mul_pow] at h
    have hq : w x (k + 1) + c * d (k + 1) ≤ w x k + c * (β^2 * d k) := by
      dsimp [w, d]
      linarith only [h]
    have hβt : 0 ≤ (t + 1) * β := mul_nonneg (by linarith) hβ
    have hβle : (t + 1) * β ≤ t - 2 := by
      have hαdiv : 0 ≤ α / t := div_nonneg (by linarith) htpos.le
      have htid : t * (α / t) = α := by field_simp
      dsimp only [β]
      linarith only [hαdiv, htid, hα]
    have hsq : (t + 1)^2 * β^2 ≤ t^2 - t := by
      rw [← mul_pow]
      nlinarith only [mul_le_mul hβle hβle hβt (sub_nonneg.mpr ht), ht]
    have hD := mul_le_mul_of_nonneg_right hsq (mul_nonneg hc.le (sq_nonneg ‖z k - z (k-1)‖))
    change (t + 1)^2 * β^2 * (c * d k) ≤ (t^2 - t) * (c * d k) at hD
    have hW := mul_le_mul_of_nonneg_right
      (show (t + 1)^2 ≤ t^2 + 3*t by nlinarith only [ht]) (hw x hx k (ht2 n))
    have hmul := mul_le_mul_of_nonneg_left hq (sq_nonneg (t + 1))
    rw [show n + 1 + N = k + 1 by dsimp [k]; omega]
    change ((↑(k + 1) : ℝ)^2) * (w x (k + 1) + c * d (k + 1)) +
        c * (t * d k) ≤ t^2 * (w x k + c * d k) + 3 * (t * w x k)
    rw [Nat.cast_add, Nat.cast_one]
    change (t + 1)^2 * (w x (k + 1) + c * d (k + 1)) +
        c * (t * d k) ≤ t^2 * (w x k + c * d k) + 3 * (t * w x k)
    linarith only [hD, hW, hmul]
  have hsharp (x : H) (hx : ∀ u, F x ≤ F u) :
      Tendsto (fun k : ℕ => (k : ℝ)^2 * w x k) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ => (k : ℝ)^2 * d k) atTop (𝓝 0) := by
    -- Adding the tail of the summable increases gives a decreasing energy.
    let a (n : ℕ) := 3 * (((n + N : ℕ) : ℝ) * w x (n + N))
    have ha (n : ℕ) : 0 ≤ a n :=
      mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (hw x hx _ (ht2 n)))
    have hsa : Summable a := (hsumw x hx).mul_left 3
    let e (n : ℕ) := S x (n + N) + ((∑' j, a j) - ∑ j ∈ range n, a j)
    have he (n : ℕ) : 0 ≤ e n :=
      add_nonneg (hS0 x hx n) (sub_nonneg.mpr (hsa.sum_le_tsum _ (fun j _ => ha j)))
    have hsd : Summable (fun n : ℕ => c * (((n + N : ℕ) : ℝ) * d (n + N))) := by
      refine inertial_summable_of_energy he (fun n =>
        mul_nonneg hc.le (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) ?_
      intro n
      dsimp only [e]
      rw [sum_range_succ]
      linarith only [hS x hx n]
    have hSk : Summable (fun n : ℕ => S x (n + N) / ((n + N : ℕ) : ℝ)) := by
      convert (hsumw x hx).add hsd using 1
      ext n
      have hn : (0 : ℝ) < ((n + N : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < n + N from lt_of_lt_of_le (by decide) (ht2 n))
      dsimp only [S]
      field_simp [hn.ne']
    obtain ⟨l, hl⟩ := inertial_compensated_energy (hS0 x hx) ha hsa (fun n => by
      have hd : 0 ≤ c * (((n + N : ℕ) : ℝ) * d (n + N)) :=
        mul_nonneg hc.le (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      have h := hS x hx n
      change S x (n + 1 + N) ≤ S x (n + N) + a n
      linarith only [h, hd])
    rw [inertial_energy_limit_zero (hS0 x hx) hSk hl] at hl
    have hSl : Tendsto (S x) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat N).1 hl
    have htail : ∀ᶠ k : ℕ in atTop, 2 ≤ k := eventually_ge_atTop 2
    constructor
    · apply squeeze_zero' (g := S x) ?_ ?_ hSl
      · filter_upwards [htail] with k hk
        exact mul_nonneg (sq_nonneg _) (hw x hx _ hk)
      · filter_upwards with k
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (mul_nonneg hc.le (sq_nonneg _))) (sq_nonneg _)
    · have hbound := hSl.const_mul c⁻¹
      rw [mul_zero] at hbound
      apply squeeze_zero' (g := fun k => c⁻¹ * S x k) ?_ ?_ hbound
      · exact Eventually.of_forall (fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      · filter_upwards [htail] with k hk
        have h := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (a := c * d k) (hw x hx k hk)) (sq_nonneg (k : ℝ))
        have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le)
        change _ ≤ c⁻¹ * S x k at h'
        have heq : c⁻¹ * ((k : ℝ)^2 * (c * d k)) = (k : ℝ)^2 * d k := by
          field_simp [hc.ne']
        simpa only [heq] using h'
  have htail : ∀ᶠ k : ℕ in atTop, N ≤ k := eventually_ge_atTop N
  have hdist (x : H) (hx : ∀ u, F x ≤ F u) :
      ∃ l : ℝ, Tendsto (fun k => ‖z k - x‖) atTop (𝓝 l) := by
    obtain ⟨l, hl⟩ := inertial_energy_limit (e := fun n => E x (n + N))
      ⟨0, by rintro _ ⟨n, rfl⟩; exact hE0 x hx n⟩ (fun n => by
        have he := hE x hx n
        have hnonneg := mul_nonneg (sub_nonneg.mpr hα.le)
          (mul_nonneg (Nat.cast_nonneg (n + N)) (hw x hx _ (ht2 n)))
        linarith only [he, hnonneg])
    have hEl : Tendsto (E x) atTop (𝓝 l) := (tendsto_add_atTop_iff_nat N).1 hl
    obtain ⟨hgap, hinc⟩ := hsharp x hx
    have hwe : Tendsto (fun k : ℕ => ((k : ℝ) - 1)^2 * w x k) atTop (𝓝 0) := by
      apply squeeze_zero' ?_ ?_ hgap
      · filter_upwards [htail] with k hk
        exact mul_nonneg (sq_nonneg _) (hw x hx k (hN2.trans hk))
      · filter_upwards [htail] with k hk
        have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hN2.trans hk
        exact mul_le_mul_of_nonneg_right (by nlinarith only [h2]) (hw x hx k (hN2.trans hk))
    have hv2 : Tendsto (fun k => ‖v x k‖^2) atTop (𝓝 (l / c)) := by
      have h := (hEl.sub hwe).div_const c
      simp only [sub_zero] at h
      apply h.congr
      intro k
      dsimp [E]
      field_simp [hc.ne']
      ring
    have hv : Tendsto (fun k => ‖v x k‖) atTop (𝓝 (Real.sqrt (l / c))) := by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto (l / c)).comp hv2
    let m (k : ℕ) := ((k : ℝ) - α) • (z k - z (k - 1))
    have hm2 : Tendsto (fun k => ‖m k‖^2) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall (fun k => sq_nonneg _)) ?_ hinc
      filter_upwards [htail] with k hk
      have htk : α ≤ (k : ℝ) := hNα.trans (Nat.cast_le.mpr hk)
      have hα0 : 0 ≤ α := by linarith
      dsimp only [m]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htk), mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr htk) (sub_le_self _ hα0) 2) (sq_nonneg _)
    have hm : Tendsto (fun k => ‖m k‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto 0).comp hm2
    let u (k : ℕ) := (α - 1) • (z k - x)
    have hu : Tendsto (fun k => ‖u k‖) atTop (𝓝 (Real.sqrt (l / c))) := by
      apply hv.congr_dist
      apply squeeze_zero (fun k => dist_nonneg) ?_ hm
      intro k
      rw [Real.dist_eq]
      have heq : v x k - u k = m k := by dsimp [v, u, m]; abel
      exact (abs_norm_sub_norm_le _ _).trans_eq (congrArg norm heq)
    have hα1 : 0 < α - 1 := by linarith
    refine ⟨Real.sqrt (l / c) / (α - 1), (hu.div_const (α - 1)).congr ?_⟩
    intro k
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα1]
    field_simp [hα1.ne']
  obtain ⟨x₀, hx₀⟩ := hmin
  have hw0 : Tendsto (w x₀) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ (hsharp x₀ hx₀).1
    · filter_upwards [htail] with k hk
      exact hw x₀ hx₀ k (hN2.trans hk)
    · filter_upwards [htail] with k hk
      have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hN2.trans hk
      have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (k : ℝ)^2 by
        nlinarith only [h2, sq_nonneg ((k : ℝ) - 2)]) (hw x₀ hx₀ k (hN2.trans hk))
      simpa only [one_mul] using h
  have hFz : Tendsto (fun k => F (z k)) atTop (𝓝 (F x₀)) := by
    have hr := hw0.add_const (F x₀).toReal
    simp only [zero_add] at hr
    have ht := (continuous_coe_real_ereal.tendsto (F x₀).toReal).comp hr
    rw [hFreal x₀ (hminfinite x₀ hx₀)] at ht
    apply ht.congr'
    filter_upwards [htail] with k hk
    change (↑(w x₀ k + (F x₀).toReal) : EReal) = F (z k)
    rw [show w x₀ k + (F x₀).toReal = (F (z k)).toReal by
      exact sub_add_cancel _ _]
    exact hFreal _ (hfinite k (hN2.trans hk))
  let f₀ (x : H) : Set.Ioi (⊥ : EReal) := ⟨(f x : EReal), EReal.bot_lt_coe _⟩
  have hf₀finite (x : H) : x ∈ effectiveDomain f₀ :=
    mem_effectiveDomain_iff.mpr (EReal.coe_lt_top _)
  have hf₀ : f₀ ∈ Γ₀(H) := by
    rw [mem_gammaZero_iff]
    refine ⟨(continuous_coe_real_ereal.comp (continuous_iff_continuousAt.2
      (fun x => (hgradient x).continuousAt))).lowerSemicontinuous, ?_⟩
    refine ⟨⟨0, hf₀finite 0⟩, subset_rfl, ?_⟩
    intro x _ y _ a ha ha1
    change (↑(f (a • x + (1 - a) • y)) : EReal) ≤
      (↑a : EReal) * (f x : EReal) + (↑(1 - a) : EReal) * (f y : EReal)
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr (hconvex_f.2 (Set.mem_univ x) (Set.mem_univ y)
      ha.le (sub_nonneg.mpr ha1.le) (by ring))
  have hF₀ : f₀ + g ∈ Γ₀(H) :=
    pointwiseAdd_mem_gammaZero f₀ g hf₀ hg
      ⟨x₀, hf₀finite x₀, mem_effectiveDomain_iff.mpr
        (lt_of_le_of_ne le_top (hminfinite x₀ hx₀))⟩
  have hFeq : (f₀ + g).asEReal = F := by
    funext x
    exact pointwiseAdd_apply f₀ g x
  have hC (x : H) : x ∈ Argmin F ↔ ∀ u, F x ≤ F u := by
    rw [mem_argmin_iff, isMinOn_univ_iff]
  -- The proximal update guarantees finite objective values from the second iterate onward.
  let zs (k : ℕ) := z (k + 2)
  have hminseq : IsMinimizingSequence F zs := by
    refine ⟨?_, ?_⟩
    · intro k
      rw [mem_dom_iff]
      change F (z (k + 2)) < ⊤
      rw [← hFreal (z (k + 2)) (hfinite (k + 2) (by omega))]
      exact EReal.coe_lt_top _
    · rw [← (mem_argmin_iff_eq_sInf.mp ((hC x₀).2 hx₀))]
      exact (tendsto_add_atTop_iff_nat 2).2 hFz
  have hzs_dist (x : H) (hx : x ∈ Argmin F) :
      ∃ l : ℝ, Tendsto (fun k => ‖zs k - x‖) atTop (𝓝 l) := by
    obtain ⟨l, hl⟩ := hdist x ((hC x).1 hx)
    exact ⟨l, (tendsto_add_atTop_iff_nat 2).2 hl⟩
  have hcluster (x : H)
      (hx : IsSequentialClusterPt (fun k => toWeakSpace ℝ H (zs k)) (toWeakSpace ℝ H x)) :
      x ∈ Argmin F := by
    rw [← hFeq] at hminseq ⊢
    exact mem_argmin_of_weakSequentialClusterPoint_of_mem_gammaZero hF₀ hminseq hx
  obtain ⟨x, hx, hweak⟩ := opial_lemma ⟨x₀, (hC x₀).2 hx₀⟩ zs hzs_dist hcluster
  refine ⟨x, (hC x).1 hx, fun q => ?_, (hsharp x ((hC x).1 hx)).1⟩
  exact (tendsto_add_atTop_iff_nat 2).1 (tendsto_apply_of_tendsto_toWeakSpace hweak q)
