import Mathlib.Tactic
import Foundation.SetValued.Minty
import Foundation.Projection.BestApproximation
import Foundation.FixedPoint.Nonexpansive
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.def_2
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.def_3
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.ext_thm_3

namespace AttouchSvaiter2011

open Filter Topology

private theorem zeros_closed_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : SetValuedOperator H H)
    (hT : T.IsMaximalMonotone) : IsClosed T.zeros ∧ Convex ℝ T.zeros := by
  classical
  let J : H → H := fun a => (minty_surjective_of_maximal_monotone hT a).choose
  have hJ : ∀ a : H, ∃ u ∈ T (J a), a = J a + u := by
    intro a
    simpa [J] using (minty_surjective_of_maximal_monotone hT a).choose_spec
  have hJnonexp : LipschitzOnWith 1 J Set.univ := by
    intro a ha b hb
    rcases hJ a with ⟨ua, hua, hea⟩
    rcases hJ b with ⟨ub, hub, heb⟩
    have hm : 0 ≤ inner ℝ (ua - ub) (J a - J b) := hT.1 ua hua ub hub
    have hd : a - b = (J a - J b) + (ua - ub) := by
      calc a - b = (J a + ua) - (J b + ub) := congrArg₂ (· - ·) hea heb
           _ = (J a - J b) + (ua - ub) := by abel
    have hs : ‖J a - J b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
      calc
        ‖J a - J b‖ ^ 2 = inner ℝ (J a - J b) (J a - J b) := by
          rw [real_inner_self_eq_norm_sq]
        _ ≤ inner ℝ ((J a - J b) + (ua - ub)) ((J a - J b) + (ua - ub)) := by
          have hm' : 0 ≤ inner ℝ (J a - J b) (ua - ub) := by
            simpa [real_inner_comm] using hm
          simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq]
          nlinarith [sq_nonneg ‖ua - ub‖]
        _ = ‖a - b‖ ^ 2 := by rw [← hd, real_inner_self_eq_norm_sq]
    have hn : ‖J a - J b‖ ≤ ‖a - b‖ := by
      nlinarith [norm_nonneg (J a - J b), norm_nonneg (a - b)]
    rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal (by simpa [dist_eq_norm] using hn)
  have hfixed : T.zeros = fixedPointSetOn Set.univ J := by
    ext z
    constructor
    · intro hz
      rw [mem_fixedPointSetOn_iff]
      refine ⟨Set.mem_univ _, ?_⟩
      rcases hJ z with ⟨u, hu, heq⟩
      have hm := hT.1 u hu 0 hz
      have hu0 : u = 0 := by
        have hd : J z - z = -u := by
          calc J z - z = J z - (J z + u) := congrArg (fun w => J z - w) heq
               _ = -u := by abel
        rw [sub_zero, hd, inner_neg_right, real_inner_self_eq_norm_sq] at hm
        have : ‖u‖ = 0 := by nlinarith [sq_nonneg ‖u‖]
        exact norm_eq_zero.mp this
      calc J z = J z + 0 := (add_zero _).symm
           _ = J z + u := by rw [hu0]
           _ = z := heq.symm
    · intro hz
      rw [mem_fixedPointSetOn_iff] at hz
      rcases hJ z with ⟨u, hu, heq⟩
      have hu0 : u = 0 := by
        rw [hz.2] at heq
        apply add_left_cancel (a := z)
        simpa using heq.symm
      simpa only [hz.2, hu0] using hu
  rw [hfixed]
  exact isClosed_and_convex_fixedPointSet_of_nonexpansiveOn Set.univ_nonempty isClosed_univ
    convex_univ hJnonexp

/-- Proposition 5.1: exponentially increasing Yosida index selects the projected zero. -/
theorem exponential_tikhonov_selection :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (T : SetValuedOperator H H) (x v : ℝ → H) (lambda0 : ℝ) (x0 v0 : H),
      T.IsMaximalMonotone → 0 < lambda0 →
      IsStrongGlobalSolution T (fun t => lambda0 * Real.exp (-t)) x v x0 v0 →
      (∀ t, 0 ≤ t → x t + (Real.exp t / lambda0) • v t = x0 + lambda0⁻¹ • v0) →
      Set.Nonempty T.zeros →
      ∃ xstar, xstar ∈ T.zeros ∧
        (∀ y ∈ T.zeros, ‖x0 + lambda0⁻¹ • v0 - xstar‖ ≤ ‖x0 + lambda0⁻¹ • v0 - y‖) ∧
        (∀ t, 0 ≤ t → ‖x t - (x0 + lambda0⁻¹ • v0)‖ ≤ ‖xstar - (x0 + lambda0⁻¹ • v0)‖) ∧
        (∀ t, 0 ≤ t → ‖v t‖ ≤ lambda0 * Real.exp (-t) * ‖xstar - (x0 + lambda0⁻¹ • v0)‖) ∧
        Tendsto x atTop (𝓝 xstar) := by
  intro H _ _ _ T x v a0 x0 v0 hT hpos hsol hres hzero
  classical
  let z0 : H := x0 + a0⁻¹ • v0
  have hgraph : ∀ t, 0 ≤ t → v t ∈ T (x t) := hsol.2.2.2.1
  have hresid : ∀ t, 0 ≤ t → v t = (a0 * Real.exp (-t)) • (z0 - x t) := by
    intro t ht
    have hinv := hres t ht
    have hz : z0 - x t = (Real.exp t / a0) • v t := by
      dsimp [z0]
      rw [← hinv]
      abel
    have hcoef : (a0 * Real.exp (-t)) * (Real.exp t / a0) = 1 := by
      field_simp [Real.exp_ne_zero]
      rw [← Real.exp_add]
      norm_num
    calc
      v t = 1 • v t := (one_smul ℝ (v t)).symm
      _ = ((a0 * Real.exp (-t)) * (Real.exp t / a0)) • v t := by rw [hcoef]
      _ = (a0 * Real.exp (-t)) • ((Real.exp t / a0) • v t) := (smul_smul _ _ _).symm
      _ = (a0 * Real.exp (-t)) • (z0 - x t) := by rw [hz]
  rcases zeros_closed_convex T hT with ⟨hclosed, hconvex⟩
  let hCheb : IsChebyshev T.zeros := isChebyshev_of_nonempty_isClosed_convex hzero hclosed hconvex
  let p : H := projectionPoint T.zeros hCheb z0
  have hp : p ∈ T.zeros := projectionPoint_mem T.zeros hCheb z0
  have hbest : ∀ q ∈ T.zeros, ‖z0 - p‖ ≤ ‖z0 - q‖ := by
    intro q hq
    have hd : dist z0 p ≤ dist z0 q := by
      rw [(projectionPoint_isBestApproximation T.zeros hCheb z0).2]
      exact Metric.infDist_le_dist_of_mem hq
    simpa [dist_eq_norm] using hd
  have hdist : ∀ t, 0 ≤ t → ‖x t - z0‖ ≤ ‖p - z0‖ := by
    intro t ht
    have hm := hT.1 (v t) (hgraph t ht) 0 hp
    rw [hresid t ht, sub_zero, real_inner_smul_left] at hm
    have hi : 0 ≤ inner ℝ (p - x t) (x t - z0) := by
      have he : 0 < a0 * Real.exp (-t) := mul_pos hpos (Real.exp_pos _)
      rw [show z0 - x t = -(x t - z0) by abel,
        show x t - p = -(p - x t) by abel,
        inner_neg_left, inner_neg_right] at hm
      ring_nf at hm
      have hm' : 0 ≤ (a0 * Real.exp (-t)) * inner ℝ (p - x t) (x t - z0) := by
        simpa only [real_inner_comm] using hm
      nlinarith
    have hs : ‖p - z0‖ ^ 2 = ‖p - x t‖ ^ 2 + 2 * inner ℝ (p - x t) (x t - z0) + ‖x t - z0‖ ^ 2 := by
      rw [show p - z0 = (p - x t) + (x t - z0) by abel, norm_add_sq_real]
    nlinarith [norm_nonneg (p - z0), norm_nonneg (x t - z0), sq_nonneg ‖p - x t‖]
  have hvel : ∀ t, 0 ≤ t → ‖v t‖ ≤ a0 * Real.exp (-t) * ‖p - z0‖ := by
    intro t ht
    rw [hresid t ht, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hpos (Real.exp_pos _)), norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (hdist t ht) (mul_nonneg hpos.le (Real.exp_pos _).le)
  have hstrong : Tendsto x atTop (𝓝 p) := by
    apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, hms, hinc⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_atTop.1 hns) 0)
    let s : ℕ → ℝ := fun n => ns (ms (n + N))
    have hs_top : Tendsto s atTop atTop :=
      hns.comp (hms.tendsto_atTop.comp (tendsto_add_atTop_nat N))
    have hs_nonneg : ∀ n, 0 ≤ s n := by
      intro n
      exact hN _ ((Nat.le_add_left N n).trans (hms.id_le _))
    have heps : (∀ n, 0 < a0 * Real.exp (-(s n))) ∧ Antitone (fun n => a0 * Real.exp (-(s n))) ∧
      Tendsto (fun n => a0 * Real.exp (-(s n))) atTop (𝓝 0) := by
      refine ⟨fun n => mul_pos hpos (Real.exp_pos _), ?_, ?_⟩
      · intro m n hmn
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (neg_le_neg (hinc.monotone (Nat.add_le_add_right hmn N)))) hpos.le
      · simpa [Function.comp_def] using
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hs_top)).const_mul a0
    have hincl : ∀ n, ∃ w ∈ T (x (s n)), (a0 * Real.exp (-(s n))) • (x (s n) - z0) + w = 0 := by
      intro n
      refine ⟨v (s n), hgraph (s n) (hs_nonneg n), ?_⟩
      rw [hresid (s n) (hs_nonneg n)]
      rw [show x (s n) - z0 = -(z0 - x (s n)) by abel, smul_neg]
      exact neg_add_cancel _
    rcases tikhonov_approximation_converges_to_projection T hT (fun n => x (s n)) z0
      (fun n => a0 * Real.exp (-(s n))) heps hzero hincl with ⟨q, hq, hqbest, hqconv⟩
    have hpbest : IsBestApproximation z0 T.zeros p :=
      projectionPoint_isBestApproximation T.zeros hCheb z0
    have hqbest' : IsBestApproximation z0 T.zeros q := by
      refine ⟨hq, ?_⟩
      rw [← hpbest.2]
      simpa [dist_eq_norm] using le_antisymm (hqbest p hp) (hbest q hq)
    have hqp : q = p := (eq_projectionPoint_of_isBestApproximation T.zeros hCheb hqbest').trans
      (eq_projectionPoint_of_isBestApproximation T.zeros hCheb hpbest).symm
    refine ⟨fun n => ms (n + N), ?_⟩
    simpa [s, Function.comp_def, hqp] using hqconv
  refine ⟨p, hp, ?_, ?_, ?_, ?_⟩
  · simpa [z0] using hbest
  · intro t ht
    simpa [z0] using hdist t ht
  · intro t ht
    simpa [z0] using hvel t ht
  · exact hstrong

end AttouchSvaiter2011
