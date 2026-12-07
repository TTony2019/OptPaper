import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_4
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_5
namespace BurkeVariableMetric
open scoped InnerProductSpace
    /- The sufficient-decrease estimate encoded by the backtracking step.  This is
   the part of the Chen--Fukushima convergence argument available from the
   formalized algorithm record. -/
theorem ChenFukushimaAlgorithm.one_step_descent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (data : ChenFukushimaObjects E) (alg : ChenFukushimaAlgorithm E data) (k : ℕ)
    (hbacktrack : k = 0 ∨ ¬ (‖alg.w k‖ ≤ alg.rho * alg.eta k ∧
      data.f (alg.pA k + (alg.H k (alg.w k) - alg.w k)) ≤ (alg.M : EReal))) :
    data.f (alg.z (k + 1)) ≤ data.f (alg.z k) -
      ((alg.tau k * alg.sigma / data.lam * ‖alg.w k‖ ^ 2 : ℝ) : EReal) := by
  rcases alg.backtracking k hbacktrack with ⟨htau, hline, _⟩
  rw [alg.update k, htau]
  exact hline

/-- The approximate proximal point differs from the outer iterate by `w`. -/
theorem ChenFukushimaAlgorithm.approximate_point_eq_outer_add_displacement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (data : ChenFukushimaObjects E) (alg : ChenFukushimaAlgorithm E data) (k : ℕ) :
    alg.pA k = alg.z k + alg.w k := by
  rw [alg.approximate_displacement k]
  abel

/-- The infimum of the objective range is a lower bound for every objective value. -/
theorem ChenFukushimaObjects.infimum_le_value
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (data : ChenFukushimaObjects E) (x : E) :
    sInf (Set.range data.f) ≤ data.f x := by
  exact sInf_le ⟨x, rfl⟩

private theorem chen_fukushima_direction_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (data : ChenFukushimaObjects E) (alg : ChenFukushimaAlgorithm E data)
    (hmetric : Bornology.IsBounded (Set.range fun k => ‖alg.H k (alg.w k)‖ / ‖alg.w k‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖alg.H k (alg.w k) - alg.w k‖ ≤ C * ‖alg.w k‖ := by
  obtain ⟨R, hR⟩ := hmetric.exists_norm_le
  let C := max R 0 + 1
  have hC : 0 ≤ C := by dsimp [C]; linarith [le_max_right R 0]
  refine ⟨C, hC, fun k => ?_⟩
  have hmetric_bound : ‖alg.H k (alg.w k)‖ ≤ max R 0 * ‖alg.w k‖ := by
    by_cases hzero : alg.w k = 0
    · simp [hzero]
    have hp : 0 < ‖alg.w k‖ := norm_pos_iff.mpr hzero
    have hratio := hR _ ⟨k, rfl⟩
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hp.le)] at hratio
    exact (div_le_iff₀ hp).mp (hratio.trans (le_max_left R 0))
  calc
    _ ≤ ‖alg.H k (alg.w k)‖ + ‖alg.w k‖ := norm_sub_le _ _
    _ ≤ C * ‖alg.w k‖ := by dsimp [C]; nlinarith

private theorem chen_fukushima_objective_ceiling {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (data : ChenFukushimaObjects E) (alg : ChenFukushimaAlgorithm E data) :
    ∀ k, data.f (alg.z k) ≤ (alg.M : EReal) := by
  intro k
  induction k with
  | zero => exact alg.M_large_enough
  | succ k ih =>
    by_cases hunit : 0 < k ∧ ‖alg.w k‖ ≤ alg.rho * alg.eta k ∧
        data.f (alg.pA k + (alg.H k (alg.w k) - alg.w k)) ≤ (alg.M : EReal)
    · rw [alg.update, (alg.unit_step k hunit.1 hunit.2.1 hunit.2.2).1, one_smul]
      exact hunit.2.2
    have hbranch : k = 0 ∨ ¬ (‖alg.w k‖ ≤ alg.rho * alg.eta k ∧
        data.f (alg.pA k + (alg.H k (alg.w k) - alg.w k)) ≤ (alg.M : EReal)) := by
      by_cases hk : k = 0
      · exact Or.inl hk
      · exact Or.inr (fun ht => hunit ⟨Nat.pos_of_ne_zero hk, ht⟩)
    let decrease := alg.tau k * alg.sigma / data.lam * ‖alg.w k‖ ^ 2
    have htau : 0 < alg.tau k := by
      rw [(alg.backtracking k hbranch).1]
      exact pow_pos alg.parameters.2.1.1 _
    have hdecrease : 0 ≤ decrease :=
      mul_nonneg (div_nonneg (mul_nonneg htau.le alg.parameters.1.1.le) data.lambda_pos.le)
        (sq_nonneg _)
    have hmono : data.f (alg.z k) - (decrease : EReal) ≤
        (alg.M : EReal) - (decrease : EReal) := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact add_le_add_left ih _
    exact (alg.one_step_descent data k hbranch).trans
      (hmono.trans (by rw [← EReal.coe_sub]; exact EReal.coe_le_coe_iff.mpr (sub_le_self _ hdecrease)))


private theorem chen_fukushima_sublevel_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : E → ℝ} {xmin : E}
    (hconvex : ConvexOn ℝ Set.univ F) (hcont : Continuous F)
    (hmin : ∀ x, F xmin ≤ F x) (hbounded : Bornology.IsBounded {x | F x = F xmin})
    (M : ℝ) : ∃ R : ℝ, 1 ≤ R ∧ ∀ x, F x ≤ M → ‖x - xmin‖ ≤ R := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall xmin).mp hbounded
  let radius := max r 0 + 1
  have hradius : 0 < radius := by dsimp [radius]; linarith [le_max_right r 0]
  have hrr : r < radius := by dsimp [radius]; linarith [le_max_left r 0]
  have hradial (x : E) (hx : radius < ‖x - xmin‖) :
      ∃ y ∈ Metric.sphere xmin radius,
        F y ≤ F xmin + (radius / ‖x - xmin‖) * (F x - F xmin) := by
    have hxpos : 0 < ‖x - xmin‖ := hradius.trans hx
    let t := radius / ‖x - xmin‖
    have ht : 0 ≤ t := div_nonneg hradius.le hxpos.le
    have ht1 : t ≤ 1 := (div_le_one hxpos).mpr hx.le
    refine ⟨(1 - t) • xmin + t • x, Metric.mem_sphere.mpr ?_, ?_⟩
    · rw [dist_eq_norm]
      have heq : (1 - t) • xmin + t • x - xmin = t • (x - xmin) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [heq, norm_smul, Real.norm_of_nonneg ht]
      exact div_mul_cancel₀ _ hxpos.ne'
    · have hc := hconvex.2 (Set.mem_univ xmin) (Set.mem_univ x)
        (sub_nonneg.mpr ht1) ht (show 1 - t + t = 1 by ring)
      change F ((1 - t) • xmin + t • x) ≤ (1 - t) * F xmin + t * F x at hc
      change _ ≤ F xmin + t * (F x - F xmin)
      linarith
  by_cases hex : ∃ x : E, radius < ‖x - xmin‖
  · obtain ⟨x, hx⟩ := hex
    obtain ⟨y, hy, _⟩ := hradial x hx
    obtain ⟨v, hv, hvmin⟩ :=
      (isCompact_sphere xmin radius).exists_isMinOn ⟨y, hy⟩ hcont.continuousOn
    have hgap : 0 < F v - F xmin := by
      apply sub_pos.mpr
      refine lt_of_le_of_ne (hmin v) (fun heq => ?_)
      have hvr := Metric.mem_closedBall.mp (hr (show v ∈ {x | F x = F xmin} from heq.symm))
      rw [Metric.mem_sphere.mp hv] at hvr
      exact (not_le_of_gt hrr) hvr
    refine ⟨max 1 (max radius (radius * (M - F xmin) / (F v - F xmin))), le_max_left ..,
      fun z hz => ?_⟩
    by_cases hnear : ‖z - xmin‖ ≤ radius
    · exact hnear.trans ((le_max_left ..).trans (le_max_right ..))
    · have hfar := lt_of_not_ge hnear
      have hzpos := hradius.trans hfar
      obtain ⟨w, hw, hwF⟩ := hradial z hfar
      have hmul : (F v - F xmin) * ‖z - xmin‖ ≤ radius * (M - F xmin) := by
        have h₁ : F v - F xmin ≤ (radius / ‖z - xmin‖) * (F z - F xmin) := by
          have hvw : F v ≤ F w := hvmin hw
          linarith
        have h₂ : (F v - F xmin) * ‖z - xmin‖ ≤ radius * (F z - F xmin) := by
          apply (le_div_iff₀ hzpos).mp
          rw [mul_div_right_comm]
          exact h₁
        exact h₂.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hz _) hradius.le)
      have hzR : ‖z - xmin‖ ≤ radius * (M - F xmin) / (F v - F xmin) :=
        (le_div_iff₀ hgap).mpr (by simpa only [mul_comm ‖z - xmin‖] using hmul)
      exact hzR.trans ((le_max_right ..).trans (le_max_right ..))
  · exact ⟨max 1 radius, le_max_left .., fun x _ =>
      (le_of_not_gt (fun hx => hex ⟨x, hx⟩)).trans (le_max_right ..)⟩

private def chenFukushimaUnit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {data : ChenFukushimaObjects E}
    (alg : ChenFukushimaAlgorithm E data) (k : ℕ) : Prop :=
  0 < k ∧ ‖alg.w k‖ ≤ alg.rho * alg.eta k ∧
    data.f (alg.pA k + (alg.H k (alg.w k) - alg.w k)) ≤ (alg.M : EReal)

private theorem chen_fukushima_backtrack {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {data : ChenFukushimaObjects E}
    (alg : ChenFukushimaAlgorithm E data) {k : ℕ} (hk : ¬ chenFukushimaUnit alg k) :
    k = 0 ∨ ¬ (‖alg.w k‖ ≤ alg.rho * alg.eta k ∧
      data.f (alg.pA k + (alg.H k (alg.w k) - alg.w k)) ≤ (alg.M : EReal)) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · exact Or.inl h
  · exact Or.inr (fun ht => hk ⟨h, ht⟩)

private theorem chen_fukushima_small_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {data : ChenFukushimaObjects E}
    (alg : ChenFukushimaAlgorithm E data) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ k ≥ N, chenFukushimaUnit alg k → ‖alg.w k‖ < δ := by
  classical
  let η : ℕ → ℝ := fun n => alg.eta (n + 1)
  have hηnonneg (n : ℕ) : 0 ≤ η n := by
    induction n with
    | zero => exact alg.eta_initial.ge.trans' (norm_nonneg _)
    | succ n ih =>
      by_cases h : chenFukushimaUnit alg (n + 1)
      · exact (alg.unit_step _ h.1 h.2.1 h.2.2).2.ge.trans' (norm_nonneg _)
      · exact (alg.failed_unit_step _ (Nat.succ_pos _) (fun ht => h ⟨Nat.succ_pos _, ht⟩)).ge.trans' ih
  have hanti : Antitone η := by
    apply antitone_nat_of_succ_le
    intro n
    by_cases h : chenFukushimaUnit alg (n + 1)
    · change alg.eta (n + 1 + 1) ≤ alg.eta (n + 1)
      rw [(alg.unit_step _ h.1 h.2.1 h.2.2).2]
      exact h.2.1.trans (mul_le_of_le_one_left (hηnonneg n) alg.parameters.2.2.2.le)
    · exact (alg.failed_unit_step _ (Nat.succ_pos _) (fun ht => h ⟨Nat.succ_pos _, ht⟩)).le
  have hlow : BddBelow (Set.range η) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hηnonneg n⟩
  let a := sInf (Set.range η)
  have hρ := alg.parameters.2.2.2
  have hdiff : 0 < (1 - alg.rho) * δ := mul_pos (sub_pos.mpr hρ) hδ
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_lt_of_csInf_lt (Set.range_nonempty η)
    (show a < a + (1 - alg.rho) * δ by linarith)
  refine ⟨i + 1, fun k hk hu => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu.1)
  have hn : i ≤ n := by omega
  have hupper := (hanti hn).trans_lt hi
  have hlower : a ≤ η (n + 1) := csInf_le hlow ⟨n + 1, rfl⟩
  change a ≤ alg.eta (n + 1 + 1) at hlower
  rw [(alg.unit_step _ hu.1 hu.2.1 hu.2.2).2] at hlower
  change alg.eta (n + 1) < a + (1 - alg.rho) * δ at hupper
  by_contra! hlarge
  have hnormle : ‖alg.w (n + 1)‖ ≤ alg.eta (n + 1) :=
    hu.2.1.trans (mul_le_of_le_one_left (hηnonneg n) hρ.le)
  have hgap := mul_le_mul_of_nonneg_left (hlarge.trans hnormle) (sub_nonneg.mpr hρ.le)
  nlinarith [hu.2.1]

private theorem eventually_le_of_reset_or_descent (F : ℕ → ℝ) {a B c : ℝ}
    (hlower : ∀ n, a ≤ F n) (hc : 0 < c) (N : ℕ)
    (hstep : ∀ n ≥ N, F (n + 1) ≤ B ∨ F (n + 1) ≤ F n - c) :
    ∀ᶠ n in Filter.atTop, F n ≤ B := by
  have hhit : ∃ k, F (N + k) ≤ B := by
    by_contra! hnone
    have hdrop (k : ℕ) : F (N + k) ≤ F N - (k : ℝ) * c := by
      induction k with
      | zero => simp
      | succ k ih =>
        have h := (hstep (N + k) (by omega)).resolve_left
          (by simpa only [Nat.add_assoc] using (not_le.mpr (hnone (k + 1))))
        rw [Nat.cast_succ]
        change F (N + k + 1) ≤ _
        linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((F N - a) / c)
    have hmul := (div_lt_iff₀ hc).mp hk
    linarith [hdrop k, hlower (N + k)]
  obtain ⟨k, hk⟩ := hhit
  refine Filter.eventually_atTop.mpr ⟨N + k, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction j with
  | zero => simpa using hk
  | succ j ih =>
    have h := hstep (N + k + j) (by omega)
    change F (N + k + j + 1) ≤ B
    exact h.elim id (fun hdesc => by linarith [ih (by omega)])
/-
The convergence conclusion can fail for the extended-real algorithm interface.
A counterexample uses E = ℝ², λ = 1 and the closed
convex objective f(x,y) = x²/y + a|y-1| for y > 0, f(0,0) = a, and
f = +∞ elsewhere, with a = 1/16. Its unique minimizer is (0,1), and every
exact proximal problem attains its minimum.

Set c = 1/16, yₖ = c^k/4096, x₀ = 2√y₀ and xₖ = √yₖ for k ≥ 1.
At each zₖ = (xₖ,yₖ) start the bundle at (xₖ/2,1) with supporting slope
gₖ = (xₖ,(1-c)yₖ). The first regularized cut has minimizer
pAₖ = zₖ - gₖ = (0,cyₖ). Its cut value there is
-xₖ²/4 - (1-c)yₖ(1-cyₖ) ≥ -1/2048. Thus the first test holds with
σₖ = 1/2, since f(zₖ) ≥ 1 and f(pAₖ) ≤ a.

The remaining bundle data can be supplied at every inner index. Each regularized
maximum of the existing cuts has a unique minimizer. Comparing with (0,0) and
using the first cut as a lower bound gives squared distance from pAₖ at most
2a + ‖zₖ‖² - 2ℓ₀(pAₖ) < 1/4, where ℓ₀ is the first cut. Hence each
minimizer has y < 1. By induction its y coordinate is at least cyₖ. All cuts
after the first, from points with 0 < y < 1, have vertical slope at most -a.
The first cut has vertical slope (1-c)yₖ. Increasing a candidate's vertical
coordinate from y < cyₖ to cyₖ reduces the quadratic by strictly more than
the largest possible increase in the model. All the inner iterates therefore
have finite objective values and supporting subgradients.

Take σ = 1/4, ρ = γ = 1/2, M = 5, H₀ = diag(7/8,1) and
Hₖ = diag(3/4,1) thereafter. A full step produces the displayed zₖ₊₁.
At k = 0 its objective drop exceeds σ‖w₀‖², so m₀ = 0 passes Armijo.
For k ≥ 1 the unit-step test succeeds because ‖wₖ‖ ≤ ‖wₖ₋₁‖/4 and
f(zₖ₊₁) ≤ M. The directional metric ratio is bounded by 1. Both sequences
converge to (0,0), which has objective value a > 0.
-/
/-- Accumulation points of the outer iterates and accepted bundle points for a finite-valued convex objective. -/
theorem chen_fukushima_global_convergence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (data : ChenFukushimaObjects E) (alg : ChenFukushimaAlgorithm E data)
    (hfinite : ∀ x, data.f x < ⊤)
    (hconvex : ConvexOn ℝ Set.univ (fun x => (data.f x).toReal))
    (hmin : Set.Nonempty {x | data.f x = sInf (Set.range data.f)} ∧
      Bornology.IsBounded {x | data.f x = sInf (Set.range data.f)})
    (hmetric : Bornology.IsBounded (Set.range fun k => ‖alg.H k (alg.w k)‖ / ‖alg.w k‖)) :
    (∀ x, ClusterPt x (Filter.map alg.z Filter.atTop) → data.f x = sInf (Set.range data.f)) ∧
    (∀ x, ClusterPt x (Filter.map alg.pA Filter.atTop) → data.f x = sInf (Set.range data.f)) := by
  classical
  let F : E → ℝ := fun x => (data.f x).toReal
  have hF (x : E) : data.f x = (F x : EReal) :=
    (EReal.coe_toReal (hfinite x).ne (data.proper.1 x)).symm
  have hcont : Continuous F := continuousOn_univ.mp (hconvex.continuousOn isOpen_univ)
  rcases hmin with ⟨⟨xmin, hxmin⟩, hbounded⟩
  have hminF (x : E) : F xmin ≤ F x := by
    apply EReal.coe_le_coe_iff.mp
    rw [← hF xmin, ← hF x, hxmin]
    exact data.infimum_le_value x
  have hmin_bounded : Bornology.IsBounded {x | F x = F xmin} := by
    refine hbounded.subset (fun x hx => ?_)
    change F x = F xmin at hx
    change data.f x = _
    rw [hF x, hx, ← hF xmin, hxmin]
  have hceiling (k : ℕ) : F (alg.z k) ≤ alg.M := by
    apply EReal.coe_le_coe_iff.mp
    rw [← hF]
    exact chen_fukushima_objective_ceiling data alg k
  let model : ℕ → E → EReal := fun k => data.bundleModel k (data.chosen_inner_index k)
  let b : ℕ → ℝ := fun k => (model k (alg.pA k)).toReal
  have hmodel (k : ℕ) (x : E) : model k x ≤ data.f x := by
    rw [show model k x = data.bundleModel k (data.chosen_inner_index k) x from rfl,
      data.bundle_model_eq k _ (data.chosen_inner_index_pos k)]
    exact Finset.sup'_le _ _ (fun i _ => (data.bundle_subgradient k i).2 x)
  have hb (k : ℕ) : model k (alg.pA k) = (b k : EReal) := by
    symm
    apply EReal.coe_toReal
    · exact ne_of_lt ((hmodel k _).trans_lt (by rw [hF]; exact EReal.coe_lt_top _))
    · have hj := data.chosen_inner_index_pos k
      change data.bundleModel k (data.chosen_inner_index k) (alg.pA k) ≠ ⊥
      rw [data.bundle_model_eq k _ hj]
      have hfirst := Finset.le_sup' (fun i => data.f (data.innerMinimizer k i) +
        (↑⟪data.subgradient k i, alg.pA k - data.innerMinimizer k i⟫_ℝ : EReal))
        (Finset.mem_range.mpr hj)
      rw [hF (data.innerMinimizer k 0), ← EReal.coe_add] at hfirst
      exact ne_of_gt ((bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot _)).trans_le hfirst)
  have hmodel_min (k : ℕ) (x : E) : data.lam * b k + (1 / 2) * ‖alg.w k‖ ^ 2 ≤
      data.lam * F x + (1 / 2) * ‖x - alg.z k‖ ^ 2 := by
    have hlam : (0 : EReal) ≤ (data.lam : EReal) := by exact_mod_cast data.lambda_pos.le
    have h : data.lam * model k (alg.pA k) + (1 / 2 : ℝ) * ‖alg.w k‖ ^ 2 ≤
        data.lam * data.f x + (1 / 2 : ℝ) * ‖x - alg.z k‖ ^ 2 := by
      rw [alg.approximate_displacement k, alg.approximate_proximal k,
        data.approximate_proximal_eq k, alg.outer_point k]
      exact (data.inner_minimizes_bundle k _ (data.chosen_inner_index_pos k) x).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left (hmodel k x) hlam) _)
    rw [hb k, hF x] at h
    exact_mod_cast h
  let gap : ℕ → ℝ := fun k => F (alg.z k) - b k
  -- Comparing the bundle minimum with the outer iterate controls the displacement.
  have hgap_norm (k : ℕ) : ‖alg.w k‖ ^ 2 ≤ 2 * data.lam * gap k := by
    have h := hmodel_min k (alg.z k)
    rw [sub_self, norm_zero] at h
    dsimp [gap]
    linarith
  have hgap (k : ℕ) : 0 ≤ gap k := by
    by_contra! hneg
    linarith [mul_neg_of_pos_of_neg (mul_pos (by norm_num : 0 < (2 : ℝ)) data.lambda_pos) hneg,
      hgap_norm k, sq_nonneg ‖alg.w k‖]
  have hσ := alg.parameters.1.1
  have hstop (k : ℕ) : alg.sigma * gap k ≤ F (alg.z k) - F (alg.pA k) := by
    have h := alg.inner_stopping k
    rw [hF (alg.pA k), hF (alg.z k)] at h
    change _ ≤ _ - (alg.sigmaK k : EReal) * (_ - model k (alg.pA k)) at h
    rw [hb k, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h
    have hσgap := mul_le_mul_of_nonneg_right (alg.sigma_bounds k).1.le (hgap k)
    change alg.sigma * (F (alg.z k) - b k) ≤ _
    change alg.sigma * (F (alg.z k) - b k) ≤
      alg.sigmaK k * (F (alg.z k) - b k) at hσgap
    linarith
  have hpA_le (k : ℕ) : F (alg.pA k) ≤ F (alg.z k) := by
    linarith [hstop k, mul_nonneg hσ.le (hgap k)]
  -- The algorithm's level ceiling and bounded minimizers give one compact ball
  -- containing the outer iterates, bundle iterates and all line-search trials.
  obtain ⟨R, hR, hbound⟩ := chen_fukushima_sublevel_bound hconvex hcont hminF hmin_bounded alg.M
  have hz (k : ℕ) : ‖alg.z k - xmin‖ ≤ R := hbound _ (hceiling k)
  have hp (k : ℕ) : ‖alg.pA k - xmin‖ ≤ R := hbound _ ((hpA_le k).trans (hceiling k))
  have hw (k : ℕ) : ‖alg.w k‖ ≤ 2 * R := by
    rw [alg.approximate_displacement, show alg.pA k - alg.z k =
      (alg.pA k - xmin) - (alg.z k - xmin) by abel]
    linarith [norm_sub_le (alg.pA k - xmin) (alg.z k - xmin), hz k, hp k]
  obtain ⟨C, hC, hdir⟩ := chen_fukushima_direction_bound data alg hmetric
  let d : ℕ → E := fun k => alg.H k (alg.w k) - alg.w k
  let D := C * (2 * R)
  have hD : 0 ≤ D := mul_nonneg hC (by linarith)
  have htrial_mem (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
      alg.pA k + t • d k ∈ Metric.closedBall xmin (R + D) := by
    rw [Metric.mem_closedBall, dist_eq_norm, show alg.pA k + t • d k - xmin =
      (alg.pA k - xmin) + t • d k by abel]
    have htd : ‖t • d k‖ ≤ D := by
      rw [norm_smul, Real.norm_of_nonneg ht]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans
        ((hdir k).trans (mul_le_mul_of_nonneg_left (hw k) hC))
    linarith [norm_add_le (alg.pA k - xmin) (t • d k), hp k]
  have hp_mem (k : ℕ) : alg.pA k ∈ Metric.closedBall xmin (R + D) := by
    simpa using htrial_mem k 0 le_rfl zero_le_one
  have hz_mem (k : ℕ) : alg.z k ∈ Metric.closedBall xmin (R + D) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [hz k]
  have hunif := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall xmin (R + D)).uniformContinuousOn_of_continuous hcont.continuousOn)
  have heventually (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in Filter.atTop, F (alg.z k) ≤ F xmin + ε := by
    -- A short move toward a minimizer bounds the bundle gap away from zero
    -- wherever the outer objective is separated from the minimum.
    let t := min 1 (data.lam * (ε / 2) / R ^ 2)
    have hRpos : 0 < R := by linarith
    have ht : 0 < t := lt_min zero_lt_one (by positivity [data.lambda_pos])
    have ht1 : t ≤ 1 := min_le_left _ _
    have hsmall_t : t * R ^ 2 ≤ data.lam * (ε / 2) :=
      (le_div_iff₀ (sq_pos_of_pos hRpos)).mp (min_le_right _ _)
    let g := t * (ε / 4)
    have hg : 0 < g := by dsimp [g]; positivity
    have hgap_lower (k : ℕ) (hbad : F xmin + ε / 2 ≤ F (alg.z k)) : g ≤ gap k := by
      let y := (1 - t) • alg.z k + t • xmin
      have hy : y - alg.z k = t • (xmin - alg.z k) := by
        dsimp [y]
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hnorm : ‖y - alg.z k‖ ≤ t * R := by
        rw [hy, norm_smul, Real.norm_of_nonneg ht.le, norm_sub_rev]
        exact mul_le_mul_of_nonneg_left (hz k) ht.le
      have hsq : ‖y - alg.z k‖ ^ 2 ≤ (t * R) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm _
      have hconv := hconvex.2 (Set.mem_univ (alg.z k)) (Set.mem_univ xmin)
        (sub_nonneg.mpr ht1) ht.le (show 1 - t + t = 1 by ring)
      change F y ≤ (1 - t) * F (alg.z k) + t * F xmin at hconv
      have hconv' : F y ≤ F (alg.z k) - t * (ε / 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hbad ht.le]
      have hquad : (t * R) ^ 2 ≤ t * (data.lam * (ε / 2)) := by
        rw [mul_pow, pow_two t, mul_assoc]
        exact mul_le_mul_of_nonneg_left hsmall_t ht.le
      have hfscale := mul_le_mul_of_nonneg_left hconv' data.lambda_pos.le
      have hgoal : data.lam * g ≤ data.lam * gap k := by
        dsimp [g, gap]
        linarith [hmodel_min k y, sq_nonneg ‖alg.w k‖,
          show data.lam * (F (alg.z k) - t * (ε / 2)) =
            data.lam * F (alg.z k) - data.lam * (t * (ε / 2)) by ring,
          show t * (data.lam * (ε / 2)) = 2 * (data.lam * (t * (ε / 4))) by ring,
          show data.lam * (t * (ε / 2)) = 2 * (data.lam * (t * (ε / 4))) by ring]
      exact (mul_le_mul_iff_right₀ data.lambda_pos).mp hgoal
    let margin := min (alg.sigma * g / 2) (ε / 2)
    have hm : 0 < margin := lt_min (by positivity) (by positivity)
    have hm_drop : margin ≤ alg.sigma * g / 2 := min_le_left _ _
    have hm_ε : margin ≤ ε / 2 := min_le_right _ _
    obtain ⟨δ, hδ, hclose⟩ := hunif margin hm
    let δw := min δ (δ / (C + 1))
    have hδw : 0 < δw := lt_min hδ (by positivity)
    have hsmall (k : ℕ) (hs : ‖alg.w k‖ < δw) : F (alg.z k) < F xmin + ε / 2 := by
      by_contra! hbad
      have hdist : dist (alg.z k) (alg.pA k) < δ := by
        rw [dist_comm, dist_eq_norm, ← alg.approximate_displacement]
        exact hs.trans_le (min_le_left _ _)
      have hval := hclose _ (hz_mem k) _ (hp_mem k) hdist
      rw [Real.dist_eq] at hval
      have hdrop := (mul_le_mul_of_nonneg_left (hgap_lower k hbad) hσ.le).trans (hstop k)
      linarith [(abs_lt.mp hval).2]
    obtain ⟨N, hunit_small⟩ := chen_fukushima_small_unit alg hδw
    let L := 1 + D + alg.sigma / data.lam * (2 * R) ^ 2
    have hcoef : 0 < alg.sigma / data.lam := div_pos hσ data.lambda_pos
    have hcost : 0 ≤ alg.sigma / data.lam * (2 * R) ^ 2 := by positivity
    have hL : 0 < L := by dsimp [L]; linarith
    -- One sufficiently small trial passes at every such backtracking iteration.
    obtain ⟨q, hqtail⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one alg.parameters.2.1.1.le alg.parameters.2.1.2)
      (min δ margin / L) (by positivity)
    let a := alg.gamma ^ q
    have ha : 0 < a := pow_pos alg.parameters.2.1.1 _
    have ha1 : a ≤ 1 := pow_le_one₀ alg.parameters.2.1.1.le alg.parameters.2.1.2.le
    have ha_small : dist a 0 < min δ margin / L := hqtail q le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos ha] at ha_small
    have haL := (lt_div_iff₀ hL).mp ha_small
    have haD : a * D < δ :=
      ((mul_le_mul_of_nonneg_left (by dsimp [L]; linarith : D ≤ L) ha.le).trans_lt haL).trans_le
        (min_le_left _ _)
    have ha_cost : a * (alg.sigma / data.lam * (2 * R) ^ 2) < margin :=
      ((mul_le_mul_of_nonneg_left (by dsimp [L]; linarith : _ ≤ L) ha.le).trans_lt haL).trans_le
        (min_le_right _ _)
    let c := a * (alg.sigma / data.lam) * δw ^ 2
    have hc : 0 < c := by dsimp [c]; positivity
    -- Late shortcut steps land in the desired sublevel set. A backtracking
    -- step either stays in it or decreases the objective by at least c.
    apply eventually_le_of_reset_or_descent (fun k => F (alg.z k)) (fun k => hminF _) hc N
    intro k hk
    by_cases hu : chenFukushimaUnit alg k
    · left
      have hsw := hunit_small k hk hu
      have hnorm : ‖d k‖ < δ := by
        have hh := (lt_div_iff₀ (show 0 < C + 1 by linarith)).mp
          (hsw.trans_le (min_le_right _ _))
        have hle := mul_le_mul_of_nonneg_right (show C ≤ C + 1 by linarith) (norm_nonneg (alg.w k))
        linarith [hdir k]
      have hdist : dist (alg.pA k + (1 : ℝ) • d k) (alg.pA k) < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, one_smul]
        exact hnorm
      have hval := hclose _ (htrial_mem k 1 zero_le_one le_rfl) _ (hp_mem k) hdist
      rw [Real.dist_eq] at hval
      rw [alg.update, (alg.unit_step k hu.1 hu.2.1 hu.2.2).1]
      change F (alg.pA k + (1 : ℝ) • d k) ≤ _
      linarith [(abs_lt.mp hval).2, hpA_le k, hsmall k hsw]
    · have hback := chen_fukushima_backtrack alg hu
      have hdesc := alg.one_step_descent data k hback
      rw [hF (alg.z (k + 1)), hF (alg.z k), ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at hdesc
      change F (alg.z (k + 1)) ≤ F (alg.z k) -
        alg.tau k * alg.sigma / data.lam * ‖alg.w k‖ ^ 2 at hdesc
      have htau : 0 < alg.tau k := by
        rw [(alg.backtracking k hback).1]
        exact pow_pos alg.parameters.2.1.1 _
      by_cases hbad : F xmin + ε < F (alg.z k)
      · right
        have hbad' : F xmin + ε / 2 ≤ F (alg.z k) := by linarith
        have hwlarge : δw ≤ ‖alg.w k‖ := le_of_not_gt (fun hs => (not_lt_of_ge hbad') (hsmall k hs))
        have hdist : dist (alg.pA k + a • d k) (alg.pA k) < δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.le]
          exact (mul_le_mul_of_nonneg_left
            ((hdir k).trans (mul_le_mul_of_nonneg_left (hw k) hC)) ha.le).trans_lt haD
        have hval := hclose _ (htrial_mem k a ha.le ha1) _ (hp_mem k) hdist
        rw [Real.dist_eq] at hval
        have hdrop := (mul_le_mul_of_nonneg_left (hgap_lower k hbad') hσ.le).trans (hstop k)
        have hcost_bound : a * alg.sigma / data.lam * ‖alg.w k‖ ^ 2 < margin := by
          rw [mul_div_assoc, mul_assoc]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hw k) _) hcoef.le) ha.le).trans_lt ha_cost
        have hpass : F (alg.pA k + a • d k) ≤ F (alg.z k) -
            a * alg.sigma / data.lam * ‖alg.w k‖ ^ 2 := by
          linarith [(abs_lt.mp hval).2]
        have hmle : alg.m k ≤ q := by
          apply le_of_not_gt
          intro hlt
          apply (alg.backtracking k hback).2.2 q hlt
          rw [hF (alg.pA k + alg.gamma ^ q • _), hF (alg.z k),
            ← EReal.coe_sub, EReal.coe_le_coe_iff]
          exact hpass
        have ha_le : a ≤ alg.tau k := by
          rw [(alg.backtracking k hback).1]
          exact pow_le_pow_of_le_one alg.parameters.2.1.1.le alg.parameters.2.1.2.le hmle
        have hscaled : a * (alg.sigma / data.lam) ≤ alg.tau k * (alg.sigma / data.lam) :=
          mul_le_mul_of_nonneg_right ha_le hcoef.le
        have hsquare : δw ^ 2 ≤ ‖alg.w k‖ ^ 2 := pow_le_pow_left₀ hδw.le hwlarge _
        have hc_le : c ≤ alg.tau k * alg.sigma / data.lam * ‖alg.w k‖ ^ 2 := by
          rw [mul_div_assoc]
          exact mul_le_mul hscaled hsquare (sq_nonneg _) (mul_nonneg htau.le hcoef.le)
        linarith
      · left
        have hnonneg : 0 ≤ alg.tau k * alg.sigma / data.lam * ‖alg.w k‖ ^ 2 :=
          mul_nonneg (div_nonneg (mul_nonneg htau.le hσ.le) data.lambda_pos.le) (sq_nonneg _)
        linarith
  have hcluster (u : ℕ → E) (hle : ∀ k, F (u k) ≤ F (alg.z k))
      (x : E) (hx : ClusterPt x (Filter.map u Filter.atTop)) : data.f x = sInf (Set.range data.f) := by
    have heq : F x = F xmin := by
      apply le_antisymm _ (hminF x)
      by_contra! hgt
      let ε := (F x - F xmin) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hnear : ∀ᶠ y in nhds x, F xmin + ε < F y :=
        hcont.continuousAt.eventually (Ioi_mem_nhds (by dsimp [ε]; linarith : F xmin + ε < F x))
      have hfreq := Filter.frequently_map.mp (hx.frequently hnear)
      have hnever : ∀ᶠ k in Filter.atTop, ¬ F xmin + ε < F (u k) :=
        (heventually ε hε).mono (fun k hk => not_lt_of_ge ((hle k).trans hk))
      exact hfreq hnever
    rw [hF x, heq, ← hF xmin, hxmin]
  exact ⟨hcluster alg.z (fun _ => le_rfl), hcluster alg.pA hpA_le⟩
end BurkeVariableMetric
