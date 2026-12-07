import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.algo_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_3
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.prop_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.prop_2
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.prop_5
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_6
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.prop_8
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_9
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.prop_9
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_10
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.prop_10
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_2
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_4
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_5
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_6
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_7
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_thm_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_thm_2

open Filter Topology Set

local notation "Space" n:arg => EuclideanSpace ℝ (Fin n)

/-- Under A1–A5, each inexact step has a zero, and every zero is in the feasible zone. -/
theorem inexact_bregman_proximal_step {n : ℕ}
    {C C0 V : Set (Space n)} {g : Space n → WithTop ℝ}
    (hg : IsBregmanFunction C C0 g)
    {hatT T : SetValuedOperator (Space n) (Space n)}
    (hidentity : T = operatorAdd hatT (normalCone V))
    (hhatT : SetValuedOperator.IsMaximalMonotone hatT)
    (hdomClosed : IsClosed hatT.dom) (hCdom : C ⊆ interior hatT.dom)
    (hVclosed : IsClosed V) (hVconvex : Convex ℝ V) (hzone : (C0 ∩ V).Nonempty)
    (hsolution : (variationalInequalitySolutions T C).Nonempty)
    (hcoercive : IsZoneCoerciveBregmanFunction C C0 g hg ∨
      (IsBoundaryCoerciveBregmanFunction C C0 g hg ∧ ∀ x ∈ C, gapFunction T C x < ⊤))
    {lambda ε : ℝ} (hlambda : 0 < lambda) (hε : 0 ≤ ε) {y : Space n} (hy : y ∈ C0) :
    let A := operatorAdd (operatorAdd (enlargement hatT ε hε) (normalCone V))
      (operatorScale lambda (bregmanPartialSubdifferential hg y hy))
    (∃ x, 0 ∈ A x) ∧ ∀ x, 0 ∈ A x → x ∈ C0 ∩ V := by
  dsimp only
  constructor
  · obtain ⟨x, ⟨_, hx⟩, _⟩ := exact_bregman_proximal_subproblem_external C C0 V g hg
      hatT T hidentity hhatT hdomClosed hCdom hVclosed hVconvex hzone hsolution
      hcoercive lambda hlambda y hy
    rcases hx with ⟨s, ⟨a, ha, w, hw, hs⟩, q, hq, hzero⟩
    have ha0 : a ∈ enlargement hatT 0 le_rfl x :=
      ((maximal_monotone_enlargement_properties hatT hhatT).1 x).symm ▸ ha
    have haε := (enlargement_properties hatT hatT hatT).1 hε le_rfl x ha0
    exact ⟨x, s, ⟨a, haε, w, hw, hs⟩, q, hq, hzero⟩
  · rintro x ⟨s, ⟨a, ha, w, hw, hs⟩, q, ⟨_, d, hd, hq⟩, hzero⟩
    have hdom := (bregman_three_point_properties C C0 g hg).2
      (hcoercive.imp id And.left) y hy
    rw [Set.mem_normalCone_iff_forall] at hw
    exact ⟨hdom ▸ ⟨d, hd⟩, hw.1⟩

/-- The inexact iteration admits a trajectory from each feasible initial point. -/
theorem inexact_bregman_proximal_trajectory_exists {n : ℕ}
    {C C0 V : Set (Space n)} {g : Space n → WithTop ℝ}
    (hg : IsBregmanFunction C C0 g)
    {hatT T : SetValuedOperator (Space n) (Space n)}
    (hidentity : T = operatorAdd hatT (normalCone V))
    (hhatT : SetValuedOperator.IsMaximalMonotone hatT)
    (hdomClosed : IsClosed hatT.dom) (hCdom : C ⊆ interior hatT.dom)
    (hVclosed : IsClosed V) (hVconvex : Convex ℝ V)
    (hsolution : (variationalInequalitySolutions T C).Nonempty)
    (hcoercive : IsZoneCoerciveBregmanFunction C C0 g hg ∨
      (IsBoundaryCoerciveBregmanFunction C C0 g hg ∧ ∀ x ∈ C, gapFunction T C x < ⊤))
    {stepSize ε : ℕ → ℝ} (hstepSize : ∀ k, 0 < stepSize k) (hε : ∀ k, 0 ≤ ε k)
    {x0 : Space n} (hx0 : x0 ∈ C0 ∩ V) :
    ∃ x : ℕ → Space n, x 0 = x0 ∧ ∃ hx : ∀ k, x k ∈ C0 ∩ V,
      ∀ k, 0 ∈ operatorAdd (operatorAdd (enlargement hatT (ε k) (hε k)) (normalCone V))
        (operatorScale (stepSize k) (bregmanPartialSubdifferential hg (x k) (hx k).1))
        (x (k + 1)) := by
  classical
  have hnext (k : ℕ) (y : ↥(C0 ∩ V)) :=
    inexact_bregman_proximal_step hg hidentity hhatT hdomClosed hCdom hVclosed hVconvex
      ⟨x0, hx0⟩ hsolution hcoercive (hstepSize k) (hε k) y.property.1
  let next (k : ℕ) (y : ↥(C0 ∩ V)) : ↥(C0 ∩ V) :=
    ⟨(hnext k y).1.choose, (hnext k y).2 _ (hnext k y).1.choose_spec⟩
  let path (k : ℕ) : ↥(C0 ∩ V) := Nat.rec ⟨x0, hx0⟩ next k
  refine ⟨fun k => (path k).val, rfl, fun k => (path k).property, ?_⟩
  intro k
  exact (hnext k (path k)).1.choose_spec

/-- Theorem 3: well-definedness, boundedness, cluster behavior, and convergence of (23)--(25). -/
theorem inexact_bregman_proximal_point_convergence {n : ℕ}
    (M : InexactBregmanProximalPointMethod n) :
    (∀ k, M.x k ∈ M.C0 ∩ M.V) ∧
    Bornology.IsBounded (Set.range M.x) ∧
    (∀ xstar, (∃ l : ℕ → ℕ, StrictMono l ∧ Tendsto (M.x ∘ l) atTop (𝓝 xstar)) → xstar ∈ variationalInequalitySolutions M.T M.C →
      Tendsto M.x atTop (𝓝 xstar)) ∧
    (∀ z ∈ variationalInequalitySolutions M.T M.C, ∃ xstar ustar,
      (∃ l : ℕ → ℕ, StrictMono l ∧ Tendsto (M.x ∘ l) atTop (𝓝 xstar)) ∧ ustar ∈ M.T xstar ∧ 0 ≤ inner ℝ ustar (z - xstar)) ∧
    (IsParamonotone M.hatT → ∃ xstar ∈ variationalInequalitySolutions M.T M.C, Tendsto M.x atTop (𝓝 xstar)) := by
  have hC0C : M.C0 ⊆ M.C := by
    rw [M.bregman.zone_eq_interior]
    exact interior_subset
  rcases M.stepSize_lower with ⟨lambdaHat, hlambdaHat, hlambdaLower⟩
  rcases M.stepSize_upper with ⟨lambdaTilde, hlambdaUpper⟩
  classical
  let grad : Space n → Space n := gradient (fun w ↦ (M.g w).untopD 0)
  have hx : ∀ k, M.x k ∈ M.C0 ∩ M.V := by
    intro k
    cases k with
    | zero => exact M.initial
    | succ k =>
      rcases M.proximal_step k with ⟨s, ⟨a, ha, w, hw, hs⟩, q, hq, hzero⟩
      rw [Set.mem_normalCone_iff_forall] at hw
      exact ⟨M.in_zone (k + 1), hw.1⟩
  have hDnonneg : ∀ z ∈ M.C, ∀ y ∈ M.C0, 0 ≤ bregmanDistance M.g z y := by
    intro z hz y hy
    have hzero : (0 : Space n) ∈ bregmanPartialSubdifferential M.bregman y hy y := by
      rw [bregmanPartialSubdifferential_eq_singleton M.bregman hy hy, sub_self]
      exact Set.mem_singleton _
    change _ ∧ (∀ w, (if y ∈ M.C then (bregmanDistance M.g y y : WithTop ℝ) else ⊤) +
      (inner ℝ (0 : Space n) (w - y) : WithTop ℝ) ≤
        (if w ∈ M.C then (bregmanDistance M.g w y : WithTop ℝ) else ⊤)) at hzero
    have hs := hzero.2 z
    have hdiag : bregmanDistance M.g y y = 0 := by simp [bregmanDistance]
    rw [if_pos (hC0C hy), if_pos hz, ← WithTop.coe_add, WithTop.coe_le_coe] at hs
    simpa only [hdiag, inner_zero_left, zero_add] using hs
  have hnormal_enlargement : ∀ {p w : EuclideanSpace ℝ (Fin n)},
      w ∈ normalCone M.V p → w ∈ enlargement (normalCone M.V) 0 le_rfl p := by
    intro p w hw
    rw [Set.mem_normalCone_iff_forall] at hw
    rw [enlargement]
    refine ⟨le_rfl, ?_⟩
    intro y v hv
    rw [Set.mem_normalCone_iff_forall] at hv
    have hwy : inner ℝ w (y - p) ≤ 0 := by simpa [real_inner_comm] using hw.2 y hv.1
    have hvp : inner ℝ v (p - y) ≤ 0 := by simpa [real_inner_comm] using hv.2 p hw.1
    have hwp : 0 ≤ inner ℝ w (p - y) := by
      rw [show p - y = -(y - p) by module, inner_neg_right]
      linarith
    rw [inner_sub_left]
    linarith
  have hdecomp : ∀ k, ∃ a w,
      a ∈ enlargement M.hatT (M.ε k) (M.positive_error k).le (M.x (k + 1)) ∧
      w ∈ normalCone M.V (M.x (k + 1)) ∧
      M.stepSize k • (grad (M.x k) - grad (M.x (k + 1))) = a + w := by
    intro k
    rcases M.proximal_step k with ⟨s, hs, q, hq, hzero⟩
    rcases hs with ⟨a, ha, w, hw, hsum⟩
    rcases hq with ⟨_, d, hd, hqeq⟩
    refine ⟨a, w, ha, hw, ?_⟩
    have hd' : d = grad (M.x (k + 1)) - grad (M.x k) := by
      rw [bregmanPartialSubdifferential_eq_singleton M.bregman
        (hx (k + 1)).1 (hx k).1] at hd
      simpa using hd
    have hsq : s + q = 0 := hzero.symm
    rw [hqeq, hd'] at hsq
    calc
      M.stepSize k • (grad (M.x k) - grad (M.x (k + 1))) =
          -(M.stepSize k • (grad (M.x (k + 1)) - grad (M.x k))) := by module
      _ = s := (eq_neg_of_add_eq_zero_left hsq).symm
      _ = a + w := hsum
  have huT : ∀ k, M.stepSize k • (grad (M.x k) - grad (M.x (k + 1))) ∈
      enlargement M.T (M.ε k) (M.positive_error k).le (M.x (k + 1)) := by
    intro k
    obtain ⟨a, w, ha, hw, hu⟩ := hdecomp k
    rw [hu, M.operator_identity]
    simpa only [enlargement, add_zero] using
      (enlargement_properties M.T M.hatT (normalCone M.V)).2.1
      (M.positive_error k).le le_rfl (M.x (k + 1))
      ⟨a, ha, w, hnormal_enlargement hw, rfl⟩
  have hstep : ∀ z ∈ variationalInequalitySolutions M.T M.C, ∀ k,
      bregmanDistance M.g z (M.x (k + 1)) ≤
        bregmanDistance M.g z (M.x k) + M.ε k / lambdaHat := by
    intro z hz k
    rcases hz with ⟨hzC, v, hvT, hvVIP⟩
    have hstepPos : 0 < M.stepSize k := lt_of_lt_of_le hlambdaHat (hlambdaLower k)
    have henl := (huT k).2 z v hvT
    have hvnonneg : 0 ≤ inner ℝ v (M.x (k + 1) - z) :=
      hvVIP (M.x (k + 1)) (hC0C (hx (k + 1)).1)
    have hpair : -M.ε k ≤ inner ℝ
        (M.stepSize k • (grad (M.x k) - grad (M.x (k + 1))))
        (M.x (k + 1) - z) := by
      rw [inner_sub_left] at henl
      linarith
    have hthree := (bregman_three_point_properties M.C M.C0 M.g M.bregman).1
      z hzC (M.x k) (hx k).1 (M.x (k + 1)) (hx (k + 1)).1
    have hdropnonneg : 0 ≤ bregmanDistance M.g (M.x (k + 1)) (M.x k) :=
      hDnonneg (M.x (k + 1)) (hC0C (hx (k + 1)).1) (M.x k) (hx k).1
    have hscaled : -M.ε k ≤ M.stepSize k *
        (bregmanDistance M.g z (M.x k) -
          bregmanDistance M.g z (M.x (k + 1))) := by
      rw [real_inner_smul_left] at hpair
      calc
        -M.ε k ≤ M.stepSize k *
            (bregmanDistance M.g z (M.x k) -
              bregmanDistance M.g z (M.x (k + 1)) -
              bregmanDistance M.g (M.x (k + 1)) (M.x k)) := by
          simpa [hthree] using hpair
        _ ≤ M.stepSize k *
            (bregmanDistance M.g z (M.x k) -
              bregmanDistance M.g z (M.x (k + 1))) := by
          apply mul_le_mul_of_nonneg_left
          · exact sub_le_self _ hdropnonneg
          · exact hstepPos.le
    have hdiv : bregmanDistance M.g z (M.x (k + 1)) ≤
        bregmanDistance M.g z (M.x k) + M.ε k / M.stepSize k := by
      have hquot : bregmanDistance M.g z (M.x (k + 1)) -
          bregmanDistance M.g z (M.x k) ≤ M.ε k / M.stepSize k := by
        apply (le_div_iff₀ hstepPos).mpr
        nlinarith [hscaled]
      linarith
    calc
      bregmanDistance M.g z (M.x (k + 1)) ≤
          bregmanDistance M.g z (M.x k) + M.ε k / M.stepSize k := hdiv
      _ ≤ bregmanDistance M.g z (M.x k) + M.ε k / lambdaHat := by
        exact add_le_add_right
          (div_le_div_of_nonneg_left (M.positive_error k).le hlambdaHat (hlambdaLower k)) _
  have herrorSummable : Summable (fun k => M.ε k / lambdaHat) :=
    M.summable_error.div_const lambdaHat
  have hqf : IsQuasiFejerBregman M.C M.C0 (variationalInequalitySolutions M.T M.C)
      M.g M.bregman M.x := by
    refine ⟨fun z hz => hz.1, M.in_zone, ?_⟩
    intro z hz
    exact ⟨fun k => M.ε k / lambdaHat,
      fun k => div_nonneg (M.positive_error k).le hlambdaHat.le,
      herrorSummable, hstep z hz⟩
  have hqfProperties := quasiFejer_bounded_and_cluster_convergent M.C M.C0
    (variationalInequalitySolutions M.T M.C) M.g M.bregman M.x hqf
  have hbounded := hqfProperties.1 M.solution_exists
  have hdrop : ∀ z ∈ variationalInequalitySolutions M.T M.C,
      Tendsto (fun k => bregmanDistance M.g z (M.x k) -
        bregmanDistance M.g z (M.x (k + 1))) atTop (𝓝 0) := by
    intro z hz
    let a : ℕ → ℝ := fun k => bregmanDistance M.g z (M.x k)
    let e : ℕ → ℝ := fun k => M.ε k / lambdaHat
    have hesum : Summable e := by simpa [e] using herrorSummable
    have ha0 : ∀ k, 0 ≤ a k := fun k => hDnonneg z hz.1 (M.x k) (hx k).1
    have he0 : ∀ k, 0 ≤ e k := fun k =>
      div_nonneg (M.positive_error k).le hlambdaHat.le
    have hpossum : Summable (fun k => max 0 (a k - a (k + 1))) := by
      apply summable_of_sum_range_le (fun k => le_max_left _ _)
      intro N
      calc
        ∑ k ∈ Finset.range N, max 0 (a k - a (k + 1)) ≤
            ∑ k ∈ Finset.range N, (a k - a (k + 1) + e k) := by
          gcongr with k hk
          by_cases hle : a k ≤ a (k + 1)
          · rw [max_eq_left (sub_nonpos.mpr hle)]
            linarith [hstep z hz k]
          · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hle))]
            linarith [he0 k]
        _ = (a 0 - a N) + ∑ k ∈ Finset.range N, e k := by
          rw [Finset.sum_add_distrib, Finset.sum_range_sub']
        _ ≤ a 0 + ∑' k, e k := by
          have hpref : ∑ k ∈ Finset.range N, e k ≤ ∑' k, e k :=
            hesum.sum_le_tsum (Finset.range N)
              (fun k _ => he0 k)
          linarith [ha0 N]
    have hupper : Tendsto (fun k => max 0 (a k - a (k + 1))) atTop (𝓝 0) :=
      hpossum.tendsto_atTop_zero
    have hlower : Tendsto (fun k => -e k) atTop (𝓝 0) := by
      simpa using hesum.tendsto_atTop_zero.neg
    have hmid : Tendsto (fun k => a k - a (k + 1)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper
      · intro k; linarith [hstep z hz k]
      · intro k; exact le_max_right _ _
    simpa [a] using hmid
  choose barU w hbarU hw hsum using hdecomp
  have hE0 : 0 ≤ ∑' k, M.ε k :=
    tsum_nonneg (fun k => (M.positive_error k).le)
  have hε_le_E : ∀ k, M.ε k ≤ ∑' i, M.ε i := by
    intro k
    have hsingle : ∑ i ∈ ({k} : Finset ℕ), M.ε i ≤ ∑' i, M.ε i :=
      M.summable_error.sum_le_tsum {k} (fun i _ => (M.positive_error i).le)
    simpa using hsingle
  have hrangeC : closure (Set.range M.x) ⊆ M.C := by
    apply M.bregman.closed.closure_subset_iff.2
    rintro y ⟨k, rfl⟩
    exact hC0C (hx k).1
  have hrangeInterior : closure (Set.range M.x) ⊆ interior M.hatT.dom :=
    hrangeC.trans M.C_in_hatT_domain_interior
  have hbarUbounded : Bornology.IsBounded (Set.range barU) := by
    obtain ⟨B, hB⟩ := enlargement_bounded_on_bounded_sets M.hatT
      M.hatT_maximal_monotone M.hatT_domain_closed (∑' i, M.ε i) hE0
      (Set.range M.x) hbounded hrangeInterior
    apply (Metric.isBounded_iff_subset_closedBall 0).2
    refine ⟨B, ?_⟩
    rintro u ⟨k, rfl⟩
    have hfixed : barU k ∈ enlargement M.hatT (∑' i, M.ε i) hE0 (M.x (k + 1)) :=
      (enlargement_properties M.hatT M.hatT M.hatT).1 (hε_le_E k) (M.positive_error k).le _
        (hbarU k)
    have hnorm : ‖barU k‖ ≤ B := hB (M.x (k + 1)) ⟨k + 1, rfl⟩ (barU k) hfixed
    simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm
  have hcluster_solution_converges : ∀ xstar,
      (∃ l : ℕ → ℕ, StrictMono l ∧ Tendsto (M.x ∘ l) atTop (𝓝 xstar)) →
      xstar ∈ variationalInequalitySolutions M.T M.C →
      Tendsto M.x atTop (𝓝 xstar) := by
    intro xstar hcluster hxstarSol
    exact hqfProperties.2.2 xstar hxstarSol hcluster
  have hcluster_value : ∀ z ∈ variationalInequalitySolutions M.T M.C,
      ∃ xstar ustar,
        (∃ l : ℕ → ℕ, StrictMono l ∧ Tendsto (M.x ∘ l) atTop (𝓝 xstar)) ∧
        ustar ∈ M.T xstar ∧ 0 ≤ inner ℝ ustar (z - xstar) := by
    intro z hz
    let pair : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      fun k => (M.x (k + 1), barU k)
    have hpairbounded : Bornology.IsBounded (Set.range pair) := by
      apply (hbounded.prod hbarUbounded).subset
      rintro q ⟨k, rfl⟩
      exact ⟨⟨k + 1, rfl⟩, ⟨k, rfl⟩⟩
    obtain ⟨p, hp, l, hl, hplim⟩ := tendsto_subseq_of_bounded hpairbounded
      (fun k => Set.mem_range_self k)
    let xstar : EuclideanSpace ℝ (Fin n) := p.1
    let ustar : EuclideanSpace ℝ (Fin n) := p.2
    have hxl : Tendsto (fun k => M.x (l k + 1)) atTop (𝓝 xstar) := by
      simpa [pair, xstar, Function.comp_apply] using hplim.fst_nhds
    have hul : Tendsto (barU ∘ l) atTop (𝓝 ustar) := by
      simpa [pair, ustar, Function.comp_apply] using hplim.snd_nhds
    have hxstarC : xstar ∈ M.C := by
      apply M.bregman.closed.mem_of_tendsto hxl
      filter_upwards with k
      exact hC0C (hx (l k + 1)).1
    have hxstarV : xstar ∈ M.V := by
      apply M.V_closed.mem_of_tendsto hxl
      filter_upwards with k
      exact (hx (l k + 1)).2
    have hεl : Tendsto (M.ε ∘ l) atTop (𝓝 0) :=
      M.summable_error.tendsto_atTop_zero.comp hl.tendsto_atTop
    have hhat : ustar ∈ M.hatT xstar := by
      have henl : ustar ∈ enlargement M.hatT 0 le_rfl xstar := by
        apply (enlargement_properties M.hatT M.hatT M.hatT).2.2.2.1
          (M.ε ∘ l) (fun k => M.x (l k + 1)) (barU ∘ l) 0 xstar ustar
          (fun k => (M.positive_error (l k)).le) le_rfl
        · exact hεl
        · exact hxl
        · exact hul
        · intro k
          simpa [Function.comp_apply] using hbarU (l k)
      rw [(maximal_monotone_enlargement_properties M.hatT
        M.hatT_maximal_monotone).1 xstar] at henl
      exact henl
    have hzeroNormal : (0 : EuclideanSpace ℝ (Fin n)) ∈ normalCone M.V xstar := by
      rw [Set.mem_normalCone_iff_forall]
      exact ⟨hxstarV, fun y hy => by simp⟩
    have huTstar : ustar ∈ M.T xstar := by
      rw [M.operator_identity]
      exact ⟨ustar, hhat, 0, hzeroNormal, by module⟩
    refine ⟨xstar, ustar, ?_, huTstar, ?_⟩
    · refine ⟨fun k => l k + 1, ?_, ?_⟩
      · intro i j hij
        exact Nat.add_lt_add_right (hl hij) 1
      · simpa [Function.comp_apply] using hxl
    · rcases hz with ⟨hzC, v, hvT, hvVIP⟩
      let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k =>
        M.stepSize k • (grad (M.x k) - grad (M.x (k + 1)))
      have hpairlower : ∀ k, -M.ε k ≤ inner ℝ (u k) (M.x (k + 1) - z) := by
        intro k
        have henl := (huT k).2 z v hvT
        have hvnonneg : 0 ≤ inner ℝ v (M.x (k + 1) - z) :=
          hvVIP (M.x (k + 1)) (hC0C (hx (k + 1)).1)
        dsimp [u]
        rw [inner_sub_left] at henl
        linarith
      have hpairupper : ∀ k, inner ℝ (u k) (M.x (k + 1) - z) ≤
          M.stepSize k * (bregmanDistance M.g z (M.x k) -
            bregmanDistance M.g z (M.x (k + 1))) := by
        intro k
        have hthree := (bregman_three_point_properties M.C M.C0 M.g M.bregman).1
          z hzC (M.x k) (hx k).1 (M.x (k + 1)) (hx (k + 1)).1
        have hD : 0 ≤ bregmanDistance M.g (M.x (k + 1)) (M.x k) :=
          hDnonneg (M.x (k + 1)) (hC0C (hx (k + 1)).1) (M.x k) (hx k).1
        have hstepNonneg : 0 ≤ M.stepSize k :=
          le_trans hlambdaHat.le (hlambdaLower k)
        dsimp [u]
        rw [real_inner_smul_left, ← hthree]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ hD) hstepNonneg
      have hstepBounded : IsBoundedUnder (· ≤ ·) atTop (norm ∘ M.stepSize) := by
        apply isBoundedUnder_of_eventually_le (a := lambdaTilde)
        filter_upwards with k
        change ‖M.stepSize k‖ ≤ lambdaTilde
        rw [Real.norm_eq_abs, abs_of_nonneg]
        · exact hlambdaUpper k
        · exact le_trans hlambdaHat.le (hlambdaLower k)
      have hmult : Tendsto (fun k => M.stepSize k *
          (bregmanDistance M.g z (M.x k) -
            bregmanDistance M.g z (M.x (k + 1)))) atTop (𝓝 0) :=
        Filter.isBoundedUnder_le_mul_tendsto_zero hstepBounded (hdrop z ⟨hzC, v, hvT, hvVIP⟩)
      have hlower : Tendsto (fun k => -M.ε k) atTop (𝓝 0) := by
        simpa using M.summable_error.tendsto_atTop_zero.neg
      have hpairzero : Tendsto (fun k => inner ℝ (u k) (M.x (k + 1) - z))
          atTop (𝓝 0) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hmult
        · exact hpairlower
        · exact hpairupper
      have hpairzero_l : Tendsto (fun k => inner ℝ (u (l k))
          (M.x (l k + 1) - z)) atTop (𝓝 0) :=
        hpairzero.comp hl.tendsto_atTop
      have hbarlim : Tendsto (fun k => inner ℝ (barU (l k))
          (z - M.x (l k + 1))) atTop (𝓝 (inner ℝ ustar (z - xstar))) := by
        simpa [Function.comp_apply] using (hul.inner (tendsto_const_nhds.sub hxl))
      have hnormal : ∀ k, inner ℝ (u (l k)) (z - M.x (l k + 1)) ≤
          inner ℝ (barU (l k)) (z - M.x (l k + 1)) := by
        intro k
        have hzV : z ∈ M.V := by
          rw [M.operator_identity] at hvT
          rcases hvT with ⟨a, ha, w, hwz, _⟩
          rw [Set.mem_normalCone_iff_forall] at hwz
          exact hwz.1
        have hwk := normalCone_inner_nonpos M.V (hw (l k)) hzV
        have hsumk := hsum (l k)
        dsimp [u] at hsumk ⊢
        rw [hsumk, inner_add_left]
        linarith
      have hleft : Tendsto (fun k => inner ℝ (u (l k))
          (z - M.x (l k + 1))) atTop (𝓝 0) := by
        convert hpairzero_l.neg using 1
        ext k
        rw [show z - M.x (l k + 1) = -(M.x (l k + 1) - z) by module,
          inner_neg_right]
        simp
      exact le_of_tendsto_of_tendsto hleft hbarlim (Eventually.of_forall hnormal)
  refine ⟨hx, hbounded, hcluster_solution_converges, hcluster_value, ?_⟩
  · intro hhatParam
    have hnormalParam : IsParamonotone (normalCone M.V) := by
      constructor
      · intro x y u hu v hv
        rw [Set.mem_normalCone_iff_forall] at hu hv
        have huy := hu.2 y hv.1
        have hvx := hv.2 x hu.1
        rw [inner_sub_left]
        have hxy : inner ℝ u (x - y) = -inner ℝ u (y - x) := by
          rw [show x - y = -(y - x) by module, inner_neg_right]
        have huy' : inner ℝ u (y - x) ≤ 0 := by simpa [real_inner_comm] using huy
        have hvx' : inner ℝ v (x - y) ≤ 0 := by simpa [real_inner_comm] using hvx
        linarith
      · intro x y u v hu hv hzero
        rw [Set.mem_normalCone_iff_forall] at hu hv
        have huy : inner ℝ u (y - x) ≤ 0 := by simpa [real_inner_comm] using hu.2 y hv.1
        have hvx : inner ℝ v (x - y) ≤ 0 := by simpa [real_inner_comm] using hv.2 x hu.1
        have hpair : inner ℝ (u - v) (x - y) =
            inner ℝ u (x - y) - inner ℝ v (x - y) := by rw [inner_sub_left]
        have huzero : inner ℝ u (x - y) = 0 := by
          have hux : 0 ≤ inner ℝ u (x - y) := by
            rw [show x - y = -(y - x) by module, inner_neg_right]
            linarith
          rw [hpair] at hzero
          linarith
        have hvzero : inner ℝ v (x - y) = 0 := by
          rw [hpair] at hzero
          linarith
        constructor
        · rw [Set.mem_normalCone_iff_forall]
          refine ⟨hv.1, ?_⟩
          intro q hq
          have huq := hu.2 q hq
          have hdecomp : q - y = (q - x) + (x - y) := by module
          have hzeroXY : inner ℝ (x - y) u = 0 := by
            simpa [real_inner_comm] using huzero
          rw [hdecomp, inner_add_left, hzeroXY]
          simpa using huq
        · rw [Set.mem_normalCone_iff_forall]
          refine ⟨hu.1, ?_⟩
          intro q hq
          have hvq := hv.2 q hq
          have hdecomp : q - x = (q - y) + (y - x) := by module
          have hzeroYX : inner ℝ (y - x) v = 0 := by
            rw [show y - x = -(x - y) by module, inner_neg_left]
            simpa [real_inner_comm] using hvzero
          rw [hdecomp, inner_add_left, hzeroYX]
          simpa using hvq
    have hTParam : IsParamonotone (operatorAdd M.hatT (normalCone M.V)) := by
      constructor
      · intro x y p hp q hq
        rcases hp with ⟨a, ha, b, hb, rfl⟩
        rcases hq with ⟨c, hc, d, hd, rfl⟩
        have h1 := hhatParam.1 a ha c hc
        have h2 := hnormalParam.1 b hb d hd
        rw [show (a + b) - (c + d) = (a - c) + (b - d) by module,
          inner_add_left]
        exact add_nonneg h1 h2
      · intro x y p q hp hq hzero
        rcases hp with ⟨a, ha, b, hb, rfl⟩
        rcases hq with ⟨c, hc, d, hd, rfl⟩
        have h1 := hhatParam.1 a ha c hc
        have h2 := hnormalParam.1 b hb d hd
        have hexpand : inner ℝ ((a + b) - (c + d)) (x - y) =
            inner ℝ (a - c) (x - y) + inner ℝ (b - d) (x - y) := by
          rw [show (a + b) - (c + d) = (a - c) + (b - d) by module,
            inner_add_left]
        rw [hexpand] at hzero
        have hzero1 : inner ℝ (a - c) (x - y) = 0 := by linarith
        have hzero2 : inner ℝ (b - d) (x - y) = 0 := by linarith
        rcases hhatParam.2 ha hc hzero1 with ⟨haY, hcX⟩
        rcases hnormalParam.2 hb hd hzero2 with ⟨hbY, hdX⟩
        constructor
        · exact ⟨a, haY, b, hbY, rfl⟩
        · exact ⟨c, hcX, d, hdX, rfl⟩
    rw [← M.operator_identity] at hTParam
    rcases M.solution_exists with ⟨z, hz⟩
    rcases hcluster_value z hz with ⟨xstar, ustar, hcluster, huTstar, hpairStar⟩
    rcases hcluster with ⟨l, hl, hxl⟩
    have hxstarC : xstar ∈ M.C := by
      apply M.bregman.closed.mem_of_tendsto hxl
      filter_upwards with k
      exact hC0C (hx (l k)).1
    rcases hz with ⟨hzC, v, hvT, hvVIP⟩
    have hvAtX : 0 ≤ inner ℝ v (xstar - z) := hvVIP xstar hxstarC
    have hA : inner ℝ v (z - xstar) ≤ 0 := by
      rw [show z - xstar = -(xstar - z) by module, inner_neg_right]
      linarith
    have hB : 0 ≤ inner ℝ ustar (z - xstar) := hpairStar
    have hmono : 0 ≤ inner ℝ (v - ustar) (z - xstar) :=
      hTParam.1 v hvT ustar huTstar
    have hExpand : inner ℝ (v - ustar) (z - xstar) =
        inner ℝ v (z - xstar) - inner ℝ ustar (z - xstar) := by
      rw [inner_sub_left]
    have hzeroPair : inner ℝ (v - ustar) (z - xstar) = 0 := by
      rw [hExpand] at hmono ⊢
      linarith
    rcases hTParam.2 hvT huTstar hzeroPair with ⟨hvTstar, _⟩
    have hxstarSol : xstar ∈ variationalInequalitySolutions M.T M.C := by
      refine ⟨hxstarC, v, hvTstar, ?_⟩
      intro q hqC
      have hvq : 0 ≤ inner ℝ v (q - z) := hvVIP q hqC
      have hAeq : inner ℝ v (z - xstar) = 0 := by
        rw [hExpand] at hzeroPair
        linarith
      have hdecomp : q - xstar = (q - z) + (z - xstar) := by module
      rw [hdecomp, inner_add_right, hAeq]
      simpa using hvq
    refine ⟨xstar, hxstarSol, ?_⟩
    exact hcluster_solution_converges xstar ⟨l, hl, hxl⟩ hxstarSol
