import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_5
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.lem_1

namespace Guler1991

open Filter

theorem finite_proximal_time_implies_strong_convergence_remark {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (ρ : ℕ → ℝ) (P : ProximalPointTrajectory f ρ)
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f)
    (σ : ℕ → ℝ) (limit : ℝ) (hσdef : ∀ n, σ n = proximalTime ρ n)
    (hσ : Filter.Tendsto σ Filter.atTop (nhds limit)) :
    (∀ n p : ℕ,
      ‖P.x (n + p) - P.x n‖ ≤
        (∑ j ∈ Finset.range p, ‖P.x (n + j + 1) - P.x (n + j)‖) ∧
      (∑ j ∈ Finset.range p, ‖P.x (n + j + 1) - P.x (n + j)‖) =
        (∑ j ∈ Finset.range p, ρ (n + j + 1) * ‖proximalResidual P ⟨n + j + 1, Nat.succ_pos _⟩‖) ∧
      (∑ j ∈ Finset.range p, ρ (n + j + 1) * ‖proximalResidual P ⟨n + j + 1, Nat.succ_pos _⟩‖) ≤
        (∑ j ∈ Finset.range p, ρ (n + j + 1)) * ‖proximalResidual P ⟨n + 1, Nat.succ_pos _⟩‖) ∧
    ∃ xinf, Tendsto P.x atTop (nhds xinf) ∧
      Summable (fun j : ℕ => ‖P.x (j + 1) - P.x j‖) ∧
      ‖P.x 0 - xinf‖ ≤ (∑' j : ℕ, ‖P.x (j + 1) - P.x j‖) ∧
      (∑' j : ℕ, ‖P.x (j + 1) - P.x j‖) =
        (∑' j : ℕ, ρ (j + 1) * ‖proximalResidual P ⟨j + 1, Nat.succ_pos _⟩‖) ∧
      (∑' j : ℕ, ρ (j + 1) * ‖proximalResidual P ⟨j + 1, Nat.succ_pos _⟩‖) ≤
        limit * ‖proximalResidual P 1‖ ∧
      ((minimizers f).Nonempty →
        let d := fun x => (distanceTo x (minimizers f)).toReal
        d (P.x 0) - ‖P.x 0 - xinf‖ ≤ d xinf ∧
        d (P.x 0) - limit * ‖proximalResidual P 1‖ ≤ d (P.x 0) - ‖P.x 0 - xinf‖ ∧
        (limit * ‖proximalResidual P 1‖ < d (P.x 0) → xinf ∉ minimizers f)) := by
  have hanti : Antitone (fun k : ℕ+ => ‖proximalResidual P k‖) :=
    proximal_subgradient_norm_antitone_hilbert hproper hclosed hconvex P (proximalResidual P)
      (fun _ => rfl)
  have hstep_eq (n : ℕ) : ‖P.x (n + 1) - P.x n‖ =
      ρ (n + 1) * ‖proximalResidual P ⟨n + 1, Nat.succ_pos _⟩‖ := by
    have hstep : P.x (n + 1) - P.x n =
        -(ρ (n + 1) • proximalResidual P ⟨n + 1, Nat.succ_pos _⟩) := by
      simp [proximalResidual, smul_smul, (P.positive n).ne']
    rw [hstep, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (P.positive n)]
  have htail (n p : ℕ) : ‖P.x (n + p) - P.x n‖ ≤
        ∑ j ∈ Finset.range p, ‖P.x (n + j + 1) - P.x (n + j)‖ := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Finset.sum_range_succ]
      calc
        _ ≤ ‖P.x (n + p + 1) - P.x (n + p)‖ + ‖P.x (n + p) - P.x n‖ := by
          simpa only [dist_eq_norm] using dist_triangle (P.x (n + p + 1)) (P.x (n + p)) (P.x n)
        _ ≤ _ := by linarith
  refine ⟨fun n p => ⟨htail n p, Finset.sum_congr rfl fun j _ => hstep_eq (n + j), ?_⟩, ?_⟩
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hanti (show
        (⟨n + 1, Nat.succ_pos _⟩ : ℕ+) ≤ ⟨n + j + 1, Nat.succ_pos _⟩ from
        Nat.succ_le_succ (Nat.le_add_right n j))) (P.positive _).le
  have hσcauchy : CauchySeq σ := hσ.cauchySeq
  rcases cauchySeq_bdd hσcauchy with ⟨R, hRpos, hR⟩
  have hσbound : ∀ m, σ m ≤ R + σ 0 := by
    intro m
    have hdist : dist (σ m) (σ 0) < R := hR m 0
    rw [Real.dist_eq] at hdist
    have habs : σ m - σ 0 ≤ |σ m - σ 0| := le_abs_self _
    linarith
  have hρsum : Summable (fun n : ℕ => ρ (n + 1)) := by
    refine summable_of_sum_range_le (c := R + σ 0) (fun n => (P.positive n).le) ?_
    intro n
    change proximalTime ρ n ≤ R + σ 0
    rw [← hσdef n]
    exact hσbound n
  have hstepbound : ∀ n : ℕ, ‖P.x (n + 1) - P.x n‖ ≤
      ρ (n + 1) * ‖proximalResidual P 1‖ := by
    intro n
    let k : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    have hk : (1 : ℕ+) ≤ k := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    calc
      ‖P.x (n + 1) - P.x n‖ = ρ (n + 1) * ‖proximalResidual P k‖ := hstep_eq n
      _ ≤ ρ (n + 1) * ‖proximalResidual P 1‖ :=
        mul_le_mul_of_nonneg_left (hanti hk) (P.positive n).le
  have hmajor : Summable (fun n : ℕ => ρ (n + 1) * ‖proximalResidual P 1‖) :=
    hρsum.mul_right _
  have hincsum : Summable (fun n : ℕ => ‖P.x (n + 1) - P.x n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hstepbound hmajor
  let u : ℕ → H := fun n => P.x (n + 1) - P.x n
  have huNorm : Summable (fun n => ‖u n‖) := by
    simpa [u] using hincsum
  rcases NormedAddCommGroup.summable_imp_tendsto_of_complete u huNorm with ⟨xsum, hsum⟩
  have htel : ∀ n : ℕ, P.x n = P.x 0 + ∑ i ∈ Finset.range n, u i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        P.x (n + 1) = P.x n + u n := by
          dsimp [u]
          abel
        _ = (P.x 0 + ∑ i ∈ Finset.range n, u i) + u n := by rw [ih]
        _ = P.x 0 + ∑ i ∈ Finset.range (n + 1), u i := by
          rw [Finset.sum_range_succ]
          abel
  let xinf := P.x 0 + xsum
  have hlim : Tendsto P.x atTop (nhds xinf) := by
    have hlim : Tendsto (fun n => P.x 0 + ∑ i ∈ Finset.range n, u i)
        atTop (nhds xinf) := hsum.const_add _
    exact hlim.congr fun n => (htel n).symm
  have hlength : ‖P.x 0 - xinf‖ ≤ ∑' j : ℕ, ‖P.x (j + 1) - P.x j‖ := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hlim).norm hincsum.hasSum.tendsto_sum_nat
    filter_upwards with n
    simpa [norm_sub_rev, add_comm] using htail 0 n
  have hsumρ : (∑' j : ℕ, ρ (j + 1)) = limit := by
    apply tendsto_nhds_unique hρsum.hasSum.tendsto_sum_nat
    exact hσ.congr hσdef
  have htotal : (∑' j : ℕ, ‖P.x (j + 1) - P.x j‖) ≤ limit * ‖proximalResidual P 1‖ := by
    have h := hincsum.tsum_le_tsum hstepbound hmajor
    rwa [tsum_mul_right, hsumρ] at h
  refine ⟨xinf, hlim, hincsum, hlength, tsum_congr hstep_eq, ?_, fun _ => ?_⟩
  · simpa only [← hstep_eq] using htotal
  have hmove : ‖P.x 0 - xinf‖ ≤ limit * ‖proximalResidual P 1‖ := hlength.trans htotal
  have hdist := Metric.infDist_le_infDist_add_dist
    (x := P.x 0) (y := xinf) (s := minimizers f)
  rw [dist_eq_norm] at hdist
  change (distanceTo (P.x 0) (minimizers f)).toReal ≤
    (distanceTo xinf (minimizers f)).toReal + ‖P.x 0 - xinf‖ at hdist
  refine ⟨by linarith, by linarith, fun hsmall hx => ?_⟩
  have hz : (distanceTo xinf (minimizers f)).toReal = 0 := Metric.infDist_zero_of_mem hx
  linarith

/-- Divergent total proximal time guarantees descent to the infimum. -/
theorem divergent_proximal_time_objective_convergence_remark
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (ρ : ℕ → ℝ) (P : ProximalPointTrajectory f ρ)
    (hproper : ERealFunction.IsProper f) (_hclosed : LowerSemicontinuous f)
    (hconvex : ConvexFunction ℝ f) (hdiv : Tendsto (proximalTime ρ) atTop atTop) :
    Antitone (f ∘ P.x) ∧ Tendsto (f ∘ P.x) atTop (nhds (sInf (Set.range f))) := by
  have hsupp (n : ℕ) (u : H) :
      f (P.x (n + 1)) + (inner ℝ ((ρ (n + 1))⁻¹ • (P.x n - P.x (n + 1)))
        (u - P.x (n + 1)) : ℝ) ≤ f u :=
    (proximalPoint_subdifferential_resolvent hproper hconvex (P.step n)).1 u
  obtain ⟨w, hw⟩ := hproper.2
  have hwtop : f w < ⊤ := (ERealFunction.mem_dom_iff f w).mp hw
  have hfinite (n : ℕ) : f (P.x (n + 1)) ≠ ⊤ := by
    intro hn
    have hs := hsupp n w
    rw [hn, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hs
    exact (not_le_of_gt hwtop) hs
  have hsuppReal (n : ℕ) (u : H) (hu : f u ≠ ⊤) :
      inner ℝ ((ρ (n + 1))⁻¹ • (P.x n - P.x (n + 1))) (u - P.x (n + 1)) ≤
        (f u).toReal - (f (P.x (n + 1))).toReal := by
    have hs := EReal.toReal_le_toReal (hsupp n u)
      (EReal.add_ne_bot_iff.mpr ⟨hproper.1 _, EReal.coe_ne_bot _⟩) hu
    rw [EReal.toReal_add (hfinite n) (hproper.1 _) (EReal.coe_ne_top _) (EReal.coe_ne_bot _)] at hs
    simpa only [EReal.toReal_coe, le_sub_iff_add_le, add_comm] using hs
  have hanti : Antitone (f ∘ P.x) := by
    apply antitone_nat_of_succ_le
    intro n
    change f (P.x (n + 1)) ≤ f (P.x n)
    by_cases hn : f (P.x n) = ⊤
    · simp [hn]
    rw [← EReal.coe_toReal (hfinite n) (hproper.1 _), ← EReal.coe_toReal hn (hproper.1 _),
      EReal.coe_le_coe_iff]
    have hs := hsuppReal n (P.x n) hn
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at hs
    have hp : 0 ≤ (ρ (n + 1))⁻¹ * ‖P.x n - P.x (n + 1)‖ ^ 2 := by
      exact mul_nonneg (inv_nonneg.mpr (P.positive n).le) (sq_nonneg _)
    linarith
  refine ⟨hanti, ?_⟩
  have hInf : (⨅ n, f (P.x n)) = sInf (Set.range f) := by
    apply le_antisymm _ (le_iInf fun n => sInf_le (Set.mem_range_self _))
    apply le_sInf
    rintro _ ⟨u, rfl⟩
    by_contra! hu
    have hutop : f u ≠ ⊤ := ne_top_of_lt hu
    obtain ⟨v, huv, hv⟩ := exists_between hu
    have hvtop : v ≠ ⊤ := ne_top_of_lt hv
    have hvbot : v ≠ ⊥ := ne_bot_of_gt huv
    have hδ : 0 < v.toReal - (f u).toReal := by
      apply sub_pos.mpr
      have h := EReal.coe_lt_coe_iff (x := (f u).toReal) (y := v.toReal)
      exact h.mp (by rwa [EReal.coe_toReal hutop (hproper.1 _), EReal.coe_toReal hvtop hvbot])
    have hbound (n : ℕ) : 2 * proximalTime ρ n * (v.toReal - (f u).toReal) +
        ‖u - P.x n‖ ^ 2 ≤ ‖u - P.x 0‖ ^ 2 := by
      induction n with
      | zero => simp [proximalTime]
      | succ n ih =>
        have hvn : v ≤ f (P.x (n + 1)) := hv.le.trans (iInf_le _ _)
        have hreal := EReal.toReal_le_toReal hvn hvbot (hfinite n)
        have hs := hsuppReal n u hutop
        rw [real_inner_smul_left] at hs
        have hρ := P.positive n
        have hmul := mul_le_mul_of_nonneg_left hs hρ.le
        rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] at hmul
        have hid := norm_sub_sq_real (u - P.x (n + 1)) (P.x n - P.x (n + 1))
        rw [real_inner_comm] at hid
        have hvec : u - P.x (n + 1) - (P.x n - P.x (n + 1)) = u - P.x n := by abel
        rw [hvec] at hid
        have hgap := mul_le_mul_of_nonneg_left hreal hρ.le
        have htime : proximalTime ρ (n + 1) = proximalTime ρ n + ρ (n + 1) := by
          simp only [proximalTime, Finset.sum_range_succ]
        rw [htime]
        nlinarith [sq_nonneg ‖P.x n - P.x (n + 1)‖]
    obtain ⟨n, hn⟩ := (hdiv.eventually_ge_atTop
      ((‖u - P.x 0‖ ^ 2 + 1) / (2 * (v.toReal - (f u).toReal)))).exists
    have hprod := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hδ)).mp hn
    nlinarith [hbound n, sq_nonneg ‖u - P.x n‖]
  rw [← hInf]
  exact tendsto_atTop_iInf hanti

/-- For each positive schedule of finite total mass, an affine objective gives a counterexample. -/
theorem finite_proximal_time_does_not_guarantee_objective_convergence_remark
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ (n + 1)) (limit : ℝ)
    (hlimit : Tendsto (proximalTime ρ) atTop (nhds limit)) :
    ∃ (f : ℝ → EReal) (P : ProximalPointTrajectory f ρ),
      ERealFunction.IsProper f ∧ LowerSemicontinuous f ∧ ConvexFunction ℝ f ∧
        ¬ Tendsto (f ∘ P.x) atTop (nhds (sInf (Set.range f))) := by
  let f : ℝ → EReal := fun x => (x : EReal)
  let x : ℕ → ℝ := fun n => -proximalTime ρ n
  have hx (n : ℕ) : x (n + 1) = x n - ρ (n + 1) := by
    simp [x, proximalTime, Finset.sum_range_succ]
    ring
  have hcost (n : ℕ) (z : ℝ) :
      z + ‖z - x n‖ ^ 2 / (2 * ρ (n + 1)) =
        x (n + 1) + ‖x (n + 1) - x n‖ ^ 2 / (2 * ρ (n + 1)) +
        (z - x (n + 1)) ^ 2 / (2 * ρ (n + 1)) := by
    simp only [hx, Real.norm_eq_abs, sq_abs]
    field_simp [(hρ n).ne']
    ring
  let P : ProximalPointTrajectory f ρ := {
    x := x
    positive := hρ
    step := fun n => by
      refine ⟨hρ n, fun w => EReal.coe_ne_bot w, fun z => ?_⟩
      dsimp only [f]
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hcost n z]
      exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hρ n).le))
    step_unique := fun n z hz => by
      have h := hz.2.2 (x (n + 1))
      dsimp only [f] at h
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hcost n z] at h
      have hd : (z - x (n + 1)) ^ 2 / (2 * ρ (n + 1)) ≤ 0 := by linarith
      have hs := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (hρ n))).mp hd
      have hzsq : (z - x (n + 1)) ^ 2 = 0 := le_antisymm (by simpa using hs) (sq_nonneg _)
      rw [pow_two] at hzsq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzsq).elim id id) }
  refine ⟨f, P, ⟨fun w => EReal.coe_ne_bot w, ⟨0, ?_⟩⟩,
    continuous_coe_real_ereal.lowerSemicontinuous, ?_, ?_⟩
  · exact (ERealFunction.mem_dom_iff f 0).2 (EReal.coe_lt_top _)
  · intro u v a b _ _ _
    simpa only [f, smul_eq_mul, ← EReal.coe_mul, ← EReal.coe_add] using
      (le_rfl : f (a * u + b * v) ≤ f (a * u + b * v))
  · have hbot : sInf (Set.range f) = ⊥ := by
      apply eq_bot_iff.mpr
      by_contra! h
      have htop : sInf (Set.range f) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top (0 : ℝ)) (sInf_le (Set.mem_range_self (0 : ℝ)))
      let r := (sInf (Set.range f)).toReal
      have hr : sInf (Set.range f) ≤ f (r - 1) := sInf_le (Set.mem_range_self _)
      rw [← EReal.coe_toReal htop (ne_bot_of_gt h)] at hr
      change (r : EReal) ≤ ((r - 1 : ℝ) : EReal) at hr
      exact (not_le_of_gt (by linarith : r - 1 < r)) (EReal.coe_le_coe_iff.mp hr)
    intro h
    have hlim : Tendsto (f ∘ P.x) atTop (nhds ((-limit : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp hlimit.neg
    rw [hbot] at h
    exact EReal.coe_ne_bot _ (tendsto_nhds_unique hlim h)

end Guler1991
