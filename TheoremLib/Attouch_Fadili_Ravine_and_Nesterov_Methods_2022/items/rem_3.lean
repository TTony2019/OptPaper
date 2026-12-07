import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.thm_7
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

open Filter
open scoped Topology

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (A : CompositeAssumption H) (V : AffineSubspace ℝ H)
variable (hg : ∀ z, (z ∈ V → A.g z = 0) ∧ (z ∉ V → A.g z = ⊤))

include hg in
private theorem rapg_indicator_theta (z : H) (hz : z ∈ V) :
    A.theta z = (A.f z : EReal) := by
  rw [A.theta_eq, (hg z).1 hz, add_zero]

include hg in
private theorem rapg_indicator_prox_mem {s : ℝ} (hs : 0 < s) {u p z : H} (hz : z ∈ V)
    (hp : p ∈ proximalOperator A.g A.g_proper A.g_convex A.g_lowerSemicontinuous s hs u) :
    p ∈ V := by
  by_contra hpV
  change IsMinOn (fun x => A.g x + ((‖x - u‖ ^ 2 / (2 * s) : ℝ) : EReal))
    Set.univ p at hp
  have h : A.g p + ((‖p - u‖ ^ 2 / (2 * s) : ℝ) : EReal) ≤
      A.g z + ((‖z - u‖ ^ 2 / (2 * s) : ℝ) : EReal) :=
    hp (Set.mem_univ z)
  simp [(hg p).2 hpV, (hg z).1 hz] at h

include hg in
/-- Along every feasible line through a proximal point, the squared distance
to the proximal input has derivative zero. -/
private theorem rapg_indicator_prox_orthogonal {s : ℝ} (hs : 0 < s) {u p d : H}
    (hp : p ∈ proximalOperator A.g A.g_proper A.g_convex A.g_lowerSemicontinuous s hs u)
    (hpV : p ∈ V) (hd : d ∈ V.direction) : inner ℝ (p - u) d = 0 := by
  let line : ℝ → H := fun t => p + t • d
  have hlineV (t : ℝ) : line t ∈ V := by
    change p + t • d ∈ V
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction (V.direction.smul_mem t hd) hpV
  let objective : ℝ → ℝ := fun t => ‖line t - u‖ ^ 2
  change IsMinOn (fun x => A.g x + ((‖x - u‖ ^ 2 / (2 * s) : ℝ) : EReal))
    Set.univ p at hp
  have hlocal : IsLocalMin objective 0 := by
    apply Eventually.of_forall
    intro t
    have h : A.g p + ((‖p - u‖ ^ 2 / (2 * s) : ℝ) : EReal) ≤
        A.g (line t) + ((‖line t - u‖ ^ 2 / (2 * s) : ℝ) : EReal) :=
      hp (Set.mem_univ (line t))
    have hreal : ‖p - u‖ ^ 2 / (2 * s) ≤ ‖line t - u‖ ^ 2 / (2 * s) := by
      simpa only [(hg p).1 hpV, (hg (line t)).1 (hlineV t), zero_add, EReal.coe_le_coe_iff]
        using h
    have hnorm := (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * s)).mp hreal
    simpa [objective, line] using hnorm
  have hline : HasDerivAt (fun t : ℝ => p + t • d - u) d 0 := by
    have h : HasFDerivAt (fun t : ℝ => p + t • d - u)
        ((1 : ℝ →L[ℝ] ℝ).smulRight d) 0 := by fun_prop
    simpa using h.hasDerivAt
  have hderiv : HasDerivAt objective (2 * inner ℝ (p - u) d) 0 := by
    simpa [objective, line] using hline.norm_sq
  linarith [hlocal.hasDerivAt_eq_zero hderiv]

private theorem rapg_convex_tangent (y w : H) :
    inner ℝ (A.grad y) (w - y) ≤ A.f w - A.f y := by
  let line : ℝ →ᵃ[ℝ] H := AffineMap.lineMap y w
  have hconv : ConvexOn ℝ Set.univ (A.f ∘ line) := by
    simpa using A.f_convex.comp_affineMap line
  have hline : HasFDerivAt (fun t : ℝ => y + t • (w - y))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (w - y)) 0 := by fun_prop
  have hderiv : HasDerivAt (A.f ∘ line) (inner ℝ (A.grad y) (w - y)) 0 := by
    have h := ((A.grad_is_gradient (y + (0 : ℝ) • (w - y))).comp 0 hline).hasDerivAt
    have hfun : A.f ∘ line = fun t : ℝ => A.f (y + t • (w - y)) := by
      funext t
      simp [line, AffineMap.lineMap_apply_module', add_comm]
    rw [hfun]
    simpa using h
  have h := hconv.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ 1)
    zero_lt_one hderiv
  simpa [slope_def_field, line] using h

end

/-- On a closed affine subspace the RAPG proximal steps preserve feasibility,
and the residual estimates of Theorem 6.1 give both objective rates for `y`.
The recurrence starts at index one, so the extrapolation first controls `y 2`. -/
theorem rapg_subspace_rate_transfer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : CompositeAssumption H) (V : AffineSubspace ℝ H) (_hVclosed : IsClosed (V : Set H))
    (hg : ∀ z, (z ∈ V → A.g z = 0) ∧ (z ∉ V → A.g z = ⊤))
    (α s : ℝ) (y w : ℕ → H) (xStar : H)
    (hsL : 0 < s ∧ 0 < s * A.L ∧ s * A.L ≤ 1) (hα : 3 ≤ α)
    (hmin : IsMinOn A.theta Set.univ xStar) (hRAPG : IsRAPG A α s y w hsL.1)
    (hy0 : y 0 ∈ V) (hw0 : w 0 ∈ V) :
    let rate := fun k : ℕ => 1 / ((k : ℝ) ^ 2)
    let gap := fun k : ℕ => (A.theta (y k)).toReal - (A.theta xStar).toReal
    let distanceSq := fun k : ℕ => ‖y k - w k‖ ^ 2
    (∀ k, w k ∈ V) ∧
    (∀ k, 2 ≤ k → y k ∈ V) ∧
    (y 1 ∈ V → ∀ k, y k ∈ V) ∧
    (∀ k, 1 ≤ k → y k ∈ V →
      A.theta (y k) ≤ A.theta (w k) + (↑((1 / s) * distanceSq k) : EReal)) ∧
    Asymptotics.IsBigO atTop distanceSq rate ∧ Asymptotics.IsBigO atTop gap rate ∧
    (α > 3 → Asymptotics.IsLittleO atTop distanceSq rate ∧
      Asymptotics.IsLittleO atTop gap rate) := by
  rcases hRAPG with ⟨prox, hprox, hsteps⟩
  let T := forwardBackwardResidual A s hsL.1 prox hprox
  have hstep (k : ℕ) (hk : 1 ≤ k) :
      w k = prox (y k - s • A.grad (y k)) := by
    rw [(hsteps k hk).1, forwardBackwardResidual, smul_smul,
      mul_inv_cancel₀ hsL.1.ne', one_smul]
    abel
  have hwV (k : ℕ) : w k ∈ V := by
    rcases k with _ | j
    · exact hw0
    · rw [hstep _ (by omega)]
      exact rapg_indicator_prox_mem A V hg hsL.1 hw0 (hprox _)
  have hyV (k : ℕ) (hk : 2 ≤ k) : y k ∈ V := by
    have hm := (hsteps (k - 1) (by omega)).2
    rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at hm
    rw [hm, add_comm]
    apply AffineSubspace.vadd_mem_of_mem_direction _ (hwV (k - 1))
    exact V.direction.smul_mem _ (AffineSubspace.vsub_mem_direction (hwV _) (hwV _))
  have hxV : xStar ∈ V := by
    by_contra hx
    have h : A.theta xStar ≤ A.theta (w 0) := hmin (Set.mem_univ (w 0))
    rw [A.theta_eq xStar, (hg xStar).2 hx, rapg_indicator_theta A V hg _ hw0] at h
    simp at h
  have hf_min (z : H) (hz : z ∈ V) : A.f xStar ≤ A.f z := by
    have h : A.theta xStar ≤ A.theta z := hmin (Set.mem_univ z)
    rwa [rapg_indicator_theta A V hg _ hxV, rapg_indicator_theta A V hg _ hz,
      EReal.coe_le_coe_iff] at h
  have hestimate (k : ℕ) (hk : 1 ≤ k) (hyk : y k ∈ V) :
      A.f (y k) ≤ A.f (w k) + (1 / s) * ‖y k - w k‖ ^ 2 := by
    let d := w k - y k
    have hd : d ∈ V.direction := AffineSubspace.vsub_mem_direction (hwV k) hyk
    have hp : w k ∈ proximalOperator A.g A.g_proper A.g_convex A.g_lowerSemicontinuous
        s hsL.1 (y k - s • A.grad (y k)) := hstep k hk ▸ hprox _
    have horth := rapg_indicator_prox_orthogonal A V hg hsL.1 hp (hwV k) hd
    have hvec : w k - (y k - s • A.grad (y k)) = d + s • A.grad (y k) := by
      dsimp [d]
      abel
    rw [hvec, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at horth
    have htan := rapg_convex_tangent A (y k) (w k)
    change inner ℝ (A.grad (y k)) d ≤ _ at htan
    have heq : inner ℝ (A.grad (y k)) d = -(‖d‖ ^ 2 / s) := by
      rw [← neg_div]
      apply (eq_div_iff hsL.1.ne').2
      linarith
    rw [heq] at htan
    rw [norm_sub_rev]
    change A.f (y k) ≤ A.f (w k) + (1 / s) * ‖d‖ ^ 2
    rw [one_div_mul_eq_div]
    linarith
  obtain ⟨hwBig, hTBig, hLittle⟩ :=
    rapg_convergence A α s T w y xStar hsL prox hprox ⟨prox, hprox, hsteps⟩ hα hmin rfl
  let rate := fun k : ℕ => 1 / ((k : ℝ) ^ 2)
  have hrecip_sq (k : ℕ) : (1 / (k : ℝ)) * (1 / (k : ℝ)) = rate k := by
    simp [rate, pow_two]
  have hdist : (fun k : ℕ => ‖y k - w k‖ ^ 2) =ᶠ[atTop]
      fun k => s ^ 2 * (‖T (y k)‖ * ‖T (y k)‖) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have heq : y k - w k = s • T (y k) := by
      rw [(hsteps k hk).1]
      abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hsL.1]
    ring
  have hdBig : Asymptotics.IsBigO atTop (fun k : ℕ => ‖y k - w k‖ ^ 2) rate :=
    ((hTBig.mul hTBig).const_mul_left (s ^ 2)).congr' hdist.symm
      (Eventually.of_forall hrecip_sq)
  let wGap := fun k : ℕ => A.f (w k) - A.f xStar
  let yGap := fun k : ℕ => (A.theta (y k)).toReal - (A.theta xStar).toReal
  have hwBound {C : ℝ} (h : ∀ᶠ k : ℕ in atTop,
      A.theta (w k) ≤ A.theta xStar + (↑(C / ((k : ℝ) ^ 2)) : EReal)) :
      ∀ᶠ k in atTop, ‖wGap k‖ ≤ C * ‖rate k‖ := by
    filter_upwards [h] with k hk
    rw [rapg_indicator_theta A V hg _ (hwV k), rapg_indicator_theta A V hg _ hxV,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hk
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hf_min _ (hwV k))), Real.norm_eq_abs,
      abs_of_nonneg (by dsimp [rate]; positivity), show C * rate k = C / ((k : ℝ) ^ 2) by
        simp [rate, div_eq_mul_inv]]
    exact sub_le_iff_le_add'.2 hk
  have hgap : ∀ᶠ k in atTop, ‖yGap k‖ ≤ wGap k + (1 / s) * ‖y k - w k‖ ^ 2 := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hyk := hyV k hk
    have hy_gap_nonneg : 0 ≤ A.f (y k) - A.f xStar := sub_nonneg.mpr (hf_min _ hyk)
    have hy_gap_upper : A.f (y k) - A.f xStar ≤ wGap k + (1 / s) * ‖y k - w k‖ ^ 2 := by
      dsimp [wGap]
      linarith [hestimate k (by omega) hyk]
    simpa only [yGap, rapg_indicator_theta A V hg _ hyk, rapg_indicator_theta A V hg _ hxV,
      EReal.toReal_coe, Real.norm_eq_abs, abs_of_nonneg hy_gap_nonneg] using
      hy_gap_upper
  have hyTransfer := Asymptotics.IsBigO.of_norm_eventuallyLE hgap
  have hwRate : Asymptotics.IsBigO atTop wGap rate := by
    obtain ⟨C, hC⟩ := hwBig
    exact Asymptotics.IsBigO.of_bound C (hwBound hC)
  refine ⟨hwV, hyV, ?_, ?_, hdBig, hyTransfer.trans (hwRate.add (hdBig.const_mul_left _)), ?_⟩
  · intro hy1 k
    by_cases hk : 2 ≤ k
    · exact hyV k hk
    · have h : k = 0 ∨ k = 1 := by omega
      rcases h with rfl | rfl
      · exact hy0
      · exact hy1
  · intro k hk hyk
    rw [rapg_indicator_theta A V hg _ hyk, rapg_indicator_theta A V hg _ (hwV k),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hestimate k hk hyk
  · intro hαgt
    obtain ⟨hwLittle, hTLittle, _⟩ := hLittle hαgt
    have hdLittle : Asymptotics.IsLittleO atTop (fun k : ℕ => ‖y k - w k‖ ^ 2) rate :=
      ((hTLittle.mul hTLittle).const_mul_left (s ^ 2)).congr' hdist.symm
        (Eventually.of_forall hrecip_sq)
    have hwRateLittle : Asymptotics.IsLittleO atTop wGap rate :=
      Asymptotics.IsLittleO.of_bound fun ε hε => hwBound (hwLittle ε hε)
    exact ⟨hdLittle, hyTransfer.trans_isLittleO (hwRateLittle.add (hdLittle.const_mul_left _))⟩
