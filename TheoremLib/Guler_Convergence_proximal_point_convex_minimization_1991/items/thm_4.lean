import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.lem_2
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.ext_thm_3

namespace Guler1991

/-- A minimizer of a proper extended-real-valued function has a finite value. -/
private theorem minimizer_value_finite {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (hproper : ERealFunction.IsProper f)
    (xstar : H) (hmin : f xstar = sInf (Set.range f)) :
    f xstar ≠ ⊤ ∧ f xstar ≠ ⊥ := by
  constructor
  · obtain ⟨w, hw⟩ := hproper.2
    have hwtop : f w < ⊤ := (ERealFunction.mem_dom_iff f w).mp hw
    rw [hmin]
    exact ne_of_lt (lt_of_le_of_lt (sInf_le ⟨w, rfl⟩) hwtop)
  · exact hproper.1 xstar

/-- Every genuine proximal iterate (that is, every iterate after the initial
point) has a finite objective value when a finite minimizer exists. -/
private theorem proximal_successor_value_finite {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (hproper : ERealFunction.IsProper f)
    (xstar : H) (hmin : f xstar = sInf (Set.range f)) (i : ℕ) :
    f (P.x (i + 1)) ≠ ⊤ ∧ f (P.x (i + 1)) ≠ ⊥ := by
  obtain ⟨hstar_top, hstar_bot⟩ := minimizer_value_finite hproper xstar hmin
  constructor
  · intro htop
    rcases P.step i with ⟨_, _, hstep⟩
    have hs := hstep xstar
    have hrhs_top : f xstar +
        ((‖xstar - P.x i‖ ^ 2 / (2 * ρ (i + 1)) : ℝ) : EReal) ≠ ⊤ :=
      EReal.add_ne_top hstar_top (EReal.coe_ne_top _)
    rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hs
    exact hrhs_top (top_unique hs)
  · exact hproper.1 _

/-- The first-order supporting inequality implicit in a finite proximal
minimizer.  This is kept local because it is only the bridge needed for the
rate argument below. -/
private theorem proximal_supporting_inequality_finite {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (hproper : ERealFunction.IsProper f)
    (hconvex : ConvexFunction ℝ f) {ρ : ℝ} {x z u : H} (hρ : 0 < ρ)
    (hmin : ∀ w, f z + ((‖z - x‖ ^ 2 / (2 * ρ) : ℝ) : EReal) ≤
      f w + ((‖w - x‖ ^ 2 / (2 * ρ) : ℝ) : EReal))
    (hz_top : f z ≠ ⊤) (hu_top : f u ≠ ⊤) :
    f z + (inner ℝ (ρ⁻¹ • (x - z)) (u - z) : ℝ) ≤ f u := by
  by_contra h
  push Not at h
  let d : H := u - z
  let gap : ℝ := (f z).toReal + inner ℝ (ρ⁻¹ • (x - z)) d - (f u).toReal
  have hgap : 0 < gap := by
    dsimp [gap, d]
    rw [← EReal.coe_toReal hu_top (hproper.1 u),
      ← EReal.coe_toReal hz_top (hproper.1 z)] at h
    have h' : (f u).toReal < (f z).toReal +
        inner ℝ (ρ⁻¹ • (x - z)) (u - z) := by exact_mod_cast h
    linarith
  let C : ℝ := ‖d‖ ^ 2 / (2 * ρ)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (sq_nonneg _) (by positivity)
  let t : ℝ := gap / (2 * (C + gap))
  have hden : 0 < 2 * (C + gap) := by positivity
  have ht : 0 < t := by
    dsimp [t]
    exact div_pos hgap hden
  have ht_lt_one : t < 1 := by
    have ht_le_half : t ≤ 1 / 2 := by
      apply (div_le_iff₀ hden).2
      dsimp [t]
      nlinarith [hC]
    linarith
  have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr (le_of_lt ht_lt_one)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt_one
  have htC_lt_gap : t * C < gap := by
    have ht_eq : t * (2 * (C + gap)) = gap := by
      dsimp [t]
      field_simp
    nlinarith [hC, hgap, ht]
  have hconv := hconvex z u (1 - t) t (sub_nonneg.mpr (le_of_lt ht_lt_one))
    (le_of_lt ht) (by ring)
  have hmin' := hmin ((1 - t) • z + t • u)
  have hcomb_top : f ((1 - t) • z + t • u) ≠ ⊤ := by
    intro htop
    rw [htop] at hconv
    have hrhs_top : ((↑(1 - t) : EReal) * f z + (↑t : EReal) * f u) ≠ ⊤ := by
      apply EReal.add_ne_top
      · exact (EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
          Or.inl (by exact_mod_cast h1t_nonneg), Or.inl (EReal.coe_ne_top _), Or.inr hz_top⟩
      · exact (EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
          Or.inl (by positivity), Or.inl (EReal.coe_ne_top _), Or.inr hu_top⟩
    exact hrhs_top (top_unique hconv)
  have hcombE : f z + ((‖z - x‖ ^ 2 / (2 * ρ) : ℝ) : EReal) ≤
      ((↑(1 - t) : EReal) * f z + (↑t : EReal) * f u) +
        ((‖(1 - t) • z + t • u - x‖ ^ 2 / (2 * ρ) : ℝ) : EReal) :=
    hmin'.trans (add_le_add_left hconv _)
  have hcomb : (f z).toReal + ‖z - x‖ ^ 2 / (2 * ρ) ≤
      (1 - t) * (f z).toReal + t * (f u).toReal +
        ‖(1 - t) • z + t • u - x‖ ^ 2 / (2 * ρ) := by
    have hprod_z_top : (↑(1 - t) : EReal) * f z ≠ ⊤ :=
      (EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inl (by exact_mod_cast h1t_nonneg), Or.inl (EReal.coe_ne_top _), Or.inr hz_top⟩
    have hprod_u_top : (↑t : EReal) * f u ≠ ⊤ :=
      (EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inl (by positivity), Or.inl (EReal.coe_ne_top _), Or.inr hu_top⟩
    have hprod_z_bot : (↑(1 - t) : EReal) * f z ≠ ⊥ :=
      (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inr (hproper.1 z), Or.inl (EReal.coe_ne_top _), Or.inl (by exact_mod_cast h1t_nonneg)⟩
    have hprod_u_bot : (↑t : EReal) * f u ≠ ⊥ :=
      (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inr (hproper.1 u), Or.inl (EReal.coe_ne_top _), Or.inl (by positivity)⟩
    have hsum_top : (↑(1 - t) : EReal) * f z + (↑t : EReal) * f u ≠ ⊤ :=
      EReal.add_ne_top hprod_z_top hprod_u_top
    have hsum_bot : (↑(1 - t) : EReal) * f z + (↑t : EReal) * f u ≠ ⊥ :=
      EReal.add_ne_bot_iff.mpr ⟨hprod_z_bot, hprod_u_bot⟩
    have hh := EReal.toReal_le_toReal hcombE
      (EReal.add_ne_bot_iff.mpr ⟨hproper.1 z, EReal.coe_ne_bot _⟩)
      (EReal.add_ne_top hsum_top (EReal.coe_ne_top _))
    rw [EReal.toReal_add hz_top (hproper.1 z) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_add hsum_top hsum_bot (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_add hprod_z_top hprod_z_bot hprod_u_top hprod_u_bot,
      EReal.toReal_mul, EReal.toReal_mul] at hh
    norm_num at hh
    exact hh
  have hu : (1 - t) • z + t • u - x = (z - x) + t • d := by
    dsimp [d]
    module
  have hnorm : ‖(1 - t) • z + t • u - x‖ ^ 2 =
      ‖z - x‖ ^ 2 + 2 * t * inner ℝ (z - x) d + t ^ 2 * ‖d‖ ^ 2 := by
    rw [hu, norm_add_sq_real]
    rw [inner_smul_right]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    ring_nf
  have hlinear : inner ℝ (ρ⁻¹ • (x - z)) d = - inner ℝ (z - x) d / ρ := by
    rw [inner_smul_left]
    have hxz : x - z = -(z - x) := by module
    rw [hxz, inner_neg_left]
    rw [div_eq_mul_inv]
    rw [starRingEnd_apply, star_trivial]
    ring_nf
  have hdescent : 0 ≤ -gap + t * C := by
    rw [hnorm] at hcomb
    dsimp [gap, C]
    rw [hlinear]
    field_simp [ne_of_gt hρ] at hcomb ⊢
    nlinarith
  linarith

/-- A proximal trajectory supplies its residual as a convex subgradient at
every positive iterate.  The finite minimizer hypothesis is used only to
exclude the extended-real top value at each proximal successor. -/
theorem trajectory_proximal_residual_mem_subdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (hproper : ERealFunction.IsProper f)
    (hconvex : ConvexFunction ℝ f) (xstar : H) (hmin : f xstar = sInf (Set.range f)) :
    ∀ k : ℕ+, proximalResidual P k ∈ subdifferential f hproper hconvex (P.x k) := by
  intro k w
  change f (P.x k) + (inner ℝ (proximalResidual P k) (w - P.x k) : ℝ) ≤ f w
  by_cases hw_top : f w = ⊤
  · rw [hw_top]
    simp
  let i : ℕ := (k : ℕ) - 1
  have hk : i + 1 = k := Nat.sub_add_cancel k.pos
  have hstep := (P.step i).2.2
  have hfinite := proximal_successor_value_finite P hproper xstar hmin i
  have hsupport := proximal_supporting_inequality_finite hproper hconvex
    (P.positive i) hstep hfinite.1 hw_top
  change f (P.x (i + 1)) +
    (inner ℝ ((ρ (i + 1))⁻¹ • (P.x i - P.x (i + 1)))
      (w - P.x (i + 1)) : ℝ) ≤ f w at hsupport
  simpa [proximalResidual, i, hk] using hsupport

private theorem proximal_objective_succ_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (i : ℕ) :
    f (P.x (i + 1)) ≤ f (P.x i) := by
  rcases P.step i with ⟨_, _, hstep⟩
  have hq : (0 : EReal) ≤
      ((‖P.x (i + 1) - P.x i‖ ^ 2 / (2 * ρ (i + 1)) : ℝ) : EReal) := by
    exact_mod_cast div_nonneg (sq_nonneg _) (by positivity)
  calc
    f (P.x (i + 1)) ≤ f (P.x (i + 1)) +
        ((‖P.x (i + 1) - P.x i‖ ^ 2 / (2 * ρ (i + 1)) : ℝ) : EReal) :=
      le_add_of_nonneg_right hq
    _ ≤ f (P.x i) + ((‖P.x i - P.x i‖ ^ 2 / (2 * ρ (i + 1)) : ℝ) : EReal) := hstep _
    _ = f (P.x i) := by simp

private theorem proximal_gap_succ_le_after_initial {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ objectiveGap : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (hproper : ERealFunction.IsProper f)
    (xstar : H) (hmin : f xstar = sInf (Set.range f))
    (hgap : ∀ n, objectiveGap n = (f (P.x n) - sInf (Set.range f)).toReal) (i : ℕ) :
    objectiveGap (i + 2) ≤ objectiveGap (i + 1) := by
  obtain ⟨hstar_top, hstar_bot⟩ := minimizer_value_finite hproper xstar hmin
  obtain ⟨hnext_top, hnext_bot⟩ :=
    proximal_successor_value_finite P hproper xstar hmin (i + 1)
  obtain ⟨hcur_top, hcur_bot⟩ :=
    proximal_successor_value_finite P hproper xstar hmin i
  have hobj := proximal_objective_succ_le P (i + 1)
  have hobj_real : (f (P.x (i + 2))).toReal ≤ (f (P.x (i + 1))).toReal := by
    convert EReal.toReal_le_toReal hobj hnext_bot hcur_top using 1
  rw [hgap, hgap, ← hmin]
  rw [EReal.toReal_sub hnext_top hnext_bot hstar_top hstar_bot,
    EReal.toReal_sub hcur_top hcur_bot hstar_top hstar_bot]
  linarith

private theorem proximal_gap_nonneg_after_initial {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ objectiveGap : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (hproper : ERealFunction.IsProper f)
    (xstar : H) (hmin : f xstar = sInf (Set.range f))
    (hgap : ∀ n, objectiveGap n = (f (P.x n) - sInf (Set.range f)).toReal) (i : ℕ) :
    0 ≤ objectiveGap (i + 1) := by
  obtain ⟨hstar_top, hstar_bot⟩ := minimizer_value_finite hproper xstar hmin
  obtain ⟨hi_top, hi_bot⟩ := proximal_successor_value_finite P hproper xstar hmin i
  have hmin_le : f xstar ≤ f (P.x (i + 1)) := by
    rw [hmin]
    exact sInf_le ⟨_, rfl⟩
  have hreal : (f xstar).toReal ≤ (f (P.x (i + 1))).toReal :=
    EReal.toReal_le_toReal hmin_le hstar_bot hi_top
  rw [hgap, ← hmin, EReal.toReal_sub hi_top hi_bot hstar_top hstar_bot]
  linarith

private theorem proximalTime_tail (ρ : ℕ → ℝ) (m n : ℕ) :
    proximalTime (fun j => ρ (m + j)) n =
      proximalTime ρ (m + n) - proximalTime ρ m := by
  induction n with
  | zero => simp [proximalTime]
  | succ n ih =>
    simp only [proximalTime] at ih ⊢
    have htime : ∑ k ∈ Finset.range (m + (n + 1)), ρ (k + 1) =
        (∑ k ∈ Finset.range (m + n), ρ (k + 1)) + ρ (m + n + 1) := by
      rw [show m + (n + 1) = (m + n) + 1 by omega]
      simp only [Finset.sum_range_succ]
    rw [Finset.sum_range_succ, ih, htime]
    ring_nf

private theorem proximal_objective_gap_tail_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    {ρ objectiveGap σ : ℕ → ℝ} (P : ProximalPointTrajectory f ρ)
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f)
    (hconvex : ConvexFunction ℝ f) (xstar : H)
    (hmin : f xstar = sInf (Set.range f))
    (hgap : ∀ n, objectiveGap n = (f (P.x n) - sInf (Set.range f)).toReal)
    (hσdef : ∀ n, σ n = proximalTime ρ n) (m n : ℕ) (hmn : m < n) :
    objectiveGap n ≤ ‖P.x m - xstar‖ ^ 2 / (2 * (σ n - σ m)) := by
  let j : ℕ := n - m
  have hj : 0 < j := by dsimp [j]; omega
  have hmj : m + j = n := by dsimp [j]; omega
  let Q : ProximalPointTrajectory f (fun q => ρ (m + q)) :=
    { x := fun q => P.x (m + q)
      positive := by
        intro q
        simpa [Nat.add_assoc] using P.positive (m + q)
      step := by
        intro q
        simpa [Nat.add_assoc] using P.step (m + q)
      step_unique := by
        intro q z hz
        simpa [Nat.add_assoc] using P.step_unique (m + q) z (by simpa [Nat.add_assoc] using hz) }
  let τ : ℕ → ℝ := proximalTime (fun q => ρ (m + q))
  let y : ℕ → H := fun _ => proximalResidual Q ⟨j, hj⟩
  have hfund := fundamental_proximal_estimate f _ Q τ hproper hclosed hconvex
    (fun q => rfl) j xstar hj y rfl
  have hτpos : 0 < τ j := by
    dsimp [τ]
    unfold proximalTime
    apply Finset.sum_pos
    · intro k hk
      exact Q.positive k
    · exact Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hj)
  let D : ℝ := ‖xstar - Q.x 0‖ ^ 2 / (2 * τ j)
  let A : ℝ := ‖xstar - Q.x j‖ ^ 2 / (2 * τ j)
  let B : ℝ := τ j * ‖y j‖ ^ 2 / 2
  have hsmall : f (Q.x j) - f xstar ≤ (↑D : EReal) := by
    have hA : 0 ≤ A := by
      dsimp [A]
      exact div_nonneg (sq_nonneg _) (by positivity)
    have hB : 0 ≤ B := by
      dsimp [B]
      positivity
    calc
      f (Q.x j) - f xstar ≤
          (↑(D - A - B) : EReal) := by simpa [D, A, B] using hfund
      _ ≤ ↑D := EReal.coe_le_coe (by linarith)
  obtain ⟨hstar_top, hstar_bot⟩ := minimizer_value_finite hproper xstar hmin
  obtain ⟨hn_top, hn_bot⟩ := proximal_successor_value_finite P hproper xstar hmin (n - 1)
  have hn_succ : n - 1 + 1 = n := by omega
  have hn_top' : f (P.x n) ≠ ⊤ := by simpa [hn_succ] using hn_top
  have hn_bot' : f (P.x n) ≠ ⊥ := by simpa [hn_succ] using hn_bot
  have hsmall' : f (P.x n) - f xstar ≤ (↑D : EReal) := by
    simpa [Q, hmj] using hsmall
  have hsub_bot : f (P.x n) - f xstar ≠ ⊥ := by
    rw [← EReal.coe_toReal hn_top' hn_bot', ← EReal.coe_toReal hstar_top hstar_bot,
      ← EReal.coe_sub]
    exact EReal.coe_ne_bot _
  have hsmall_real : (f (P.x n)).toReal - (f xstar).toReal ≤
      D := by
    have hh := EReal.toReal_le_toReal hsmall' hsub_bot (EReal.coe_ne_top _)
    rw [EReal.toReal_sub hn_top' hn_bot' hstar_top hstar_bot] at hh
    simpa using hh
  have hτ : τ j = σ n - σ m := by
    dsimp [τ]
    rw [proximalTime_tail, ← hσdef, ← hσdef]
    simp [hmj]
  rw [hgap n, ← hmin, EReal.toReal_sub hn_top' hn_bot' hstar_top hstar_bot]
  simpa [D, Q, norm_sub_rev, hτ] using hsmall_real

theorem strong_convergence_has_little_o_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (ρ : ℕ → ℝ) (P : ProximalPointTrajectory f ρ)
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f)
    (xstar : H) (hmin : f xstar = sInf (Set.range f))
    (hstrong : Filter.Tendsto P.x Filter.atTop (nhds xstar))
    (objectiveGap σ : ℕ → ℝ) (hgap : ∀ n, objectiveGap n = (f (P.x n) - sInf (Set.range f)).toReal)
    (hσdef : ∀ n, σ n = proximalTime ρ n)
    (hσ : Filter.Tendsto σ Filter.atTop Filter.atTop) :
    Asymptotics.IsLittleO Filter.atTop objectiveGap (fun n ↦ (σ n)⁻¹) := by
  have hfinite : ∀ i : ℕ, f (P.x (i + 1)) ≠ ⊤ ∧ f (P.x (i + 1)) ≠ ⊥ := by
    intro i
    exact proximal_successor_value_finite P hproper xstar hmin i
  have hgap_nonneg : ∀ i : ℕ, 0 ≤ objectiveGap (i + 1) := by
    intro i
    exact proximal_gap_nonneg_after_initial P hproper xstar hmin hgap i
  have hgap_succ : ∀ i : ℕ, objectiveGap (i + 2) ≤ objectiveGap (i + 1) := by
    intro i
    exact proximal_gap_succ_le_after_initial P hproper xstar hmin hgap i
  have hσ_pos : ∀ ⦃n : ℕ⦄, 0 < n → 0 < σ n := by
    intro n hn
    rw [hσdef]
    unfold proximalTime
    apply Finset.sum_pos
    · intro k hk
      exact P.positive k
    · exact Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)
  have hσ_zero : σ 0 = 0 := by
    rw [hσdef]
    simp [proximalTime]
  have hres : ∀ k : ℕ+, proximalResidual P k ∈
      subdifferential f hproper hconvex (P.x k) := by
    exact trajectory_proximal_residual_mem_subdifferential P hproper hconvex xstar hmin
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hstrong) (Real.sqrt c) (Real.sqrt_pos.2 hc)
  let m : ℕ := max M 1
  have hmpos : 0 < m := by dsimp [m]; omega
  have hMm : M ≤ m := by dsimp [m]; exact Nat.le_max_left _ _
  have hdist : ‖P.x m - xstar‖ < Real.sqrt c := by
    simpa [dist_eq_norm] using hM m hMm
  have hDlt : ‖P.x m - xstar‖ ^ 2 < c := by
    have hsquare := (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hdist
    rwa [Real.sq_sqrt (le_of_lt hc)] at hsquare
  have hDnonneg : 0 ≤ ‖P.x m - xstar‖ ^ 2 := sq_nonneg _
  obtain ⟨Nσ, hNσ⟩ := Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 hσ) (2 * σ m))
  refine Filter.eventually_atTop.2 ⟨max (max Nσ (m + 1)) 1, ?_⟩
  intro n hn
  have hNσn : Nσ ≤ n := le_trans
    (le_trans (Nat.le_max_left Nσ (m + 1)) (Nat.le_max_left (max Nσ (m + 1)) 1)) hn
  have hmn : m < n := by
    have : m + 1 ≤ n := le_trans
      (le_trans (Nat.le_max_right Nσ (m + 1)) (Nat.le_max_left (max Nσ (m + 1)) 1)) hn
    omega
  have hnpos : 0 < n := lt_of_lt_of_le hmpos (Nat.le_of_lt hmn)
  have hσnpos : 0 < σ n := hσ_pos hnpos
  have hdenpos : 0 < σ n - σ m := by
    rw [hσdef n, hσdef m, ← show m + (n - m) = n by omega,
      ← proximalTime_tail ρ m (n - m)]
    unfold proximalTime
    apply Finset.sum_pos
    · intro k hk
      exact P.positive (m + k)
    · exact Finset.nonempty_range_iff.mpr (by omega)
  have hcomp : σ n ≤ 2 * (σ n - σ m) := by
    have hlarge := hNσ n hNσn
    nlinarith
  have htail := proximal_objective_gap_tail_bound P hproper hclosed hconvex xstar hmin
    hgap hσdef m n hmn
  have hratio : σ n / (2 * (σ n - σ m)) ≤ 1 := by
    apply (div_le_one₀ (by positivity)).2
    exact hcomp
  have hmult : σ n * objectiveGap n ≤ ‖P.x m - xstar‖ ^ 2 := by
    calc
      σ n * objectiveGap n ≤ σ n *
          (‖P.x m - xstar‖ ^ 2 / (2 * (σ n - σ m))) :=
        mul_le_mul_of_nonneg_left htail hσnpos.le
      _ = ‖P.x m - xstar‖ ^ 2 * (σ n / (2 * (σ n - σ m))) := by ring
      _ ≤ ‖P.x m - xstar‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hratio hDnonneg
      _ = ‖P.x m - xstar‖ ^ 2 := by ring
  have hpoint : objectiveGap n ≤ c * (σ n)⁻¹ := by
    apply (le_div_iff₀ hσnpos).2
    rw [mul_comm]
    exact hmult.trans (le_of_lt hDlt)
  have hgapn : 0 ≤ objectiveGap n := by
    have hnsucc : n - 1 + 1 = n := by omega
    simpa [hnsucc] using hgap_nonneg (n - 1)
  simpa [Real.norm_eq_abs, abs_of_nonneg hgapn, abs_of_pos hσnpos,
    abs_of_pos (inv_pos.mpr hσnpos)] using hpoint
end Guler1991
