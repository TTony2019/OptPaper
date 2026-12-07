import Mathlib.Tactic
import Foundation.SetValued.Monotone
import Foundation.SetValued.Minty
import Foundation.Projection.BestApproximation
import Foundation.Hilbert.WeakConvergence
import Foundation.FixedPoint.Nonexpansive
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.ext_thm_2

namespace AttouchSvaiter2011

open Filter
open Topology

private theorem zeros_isClosed_convex_of_maximal_monotone
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : SetValuedOperator H H) (hT : T.IsMaximalMonotone) :
    IsClosed T.zeros ∧ Convex ℝ T.zeros := by
  classical
  let J : H → H := fun a => (minty_surjective_of_maximal_monotone hT a).choose
  have hJ : ∀ a : H, ∃ u ∈ T (J a), a = J a + u := by
    intro a
    simpa [J] using (minty_surjective_of_maximal_monotone hT a).choose_spec
  have hJ_nonexpansive : LipschitzOnWith 1 J Set.univ := by
    intro a ha b hb
    rcases hJ a with ⟨ua, hua, hea⟩
    rcases hJ b with ⟨ub, hub, heb⟩
    have hmono : 0 ≤ inner ℝ (ua - ub) (J a - J b) := hT.1 ua hua ub hub
    have hdiff : a - b = (J a - J b) + (ua - ub) := by
      calc
        a - b = (J a + ua) - (J b + ub) := congrArg₂ (· - ·) hea heb
        _ = (J a - J b) + (ua - ub) := by abel
    have hsq : ‖J a - J b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
      calc
        ‖J a - J b‖ ^ 2 = inner ℝ (J a - J b) (J a - J b) := by
          rw [real_inner_self_eq_norm_sq]
        _ ≤ inner ℝ ((J a - J b) + (ua - ub)) ((J a - J b) + (ua - ub)) := by
          have hmono' : 0 ≤ inner ℝ (J a - J b) (ua - ub) := by
            simpa [real_inner_comm] using hmono
          simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq]
          nlinarith [sq_nonneg ‖ua - ub‖]
        _ = ‖a - b‖ ^ 2 := by
          rw [← hdiff, real_inner_self_eq_norm_sq]
    have hnorm : ‖J a - J b‖ ≤ ‖a - b‖ := by
      nlinarith [norm_nonneg (J a - J b), norm_nonneg (a - b)]
    rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
    exact ENNReal.ofReal_le_ofReal (by simpa [dist_eq_norm] using hnorm)
  have hfixed : T.zeros = fixedPointSetOn Set.univ J := by
    ext z
    constructor
    · intro hz
      rw [mem_fixedPointSetOn_iff]
      refine ⟨Set.mem_univ _, ?_⟩
      rcases hJ z with ⟨u, hu, heq⟩
      have hmono := hT.1 u hu 0 hz
      have hu0 : u = 0 := by
        have hdiff : J z - z = -u := by
          calc
            J z - z = J z - (J z + u) := congrArg (fun w => J z - w) heq
            _ = -u := by abel
        rw [sub_zero, hdiff, inner_neg_right, real_inner_self_eq_norm_sq] at hmono
        have : ‖u‖ = 0 := by nlinarith [sq_nonneg ‖u‖]
        exact norm_eq_zero.mp this
      calc
        J z = J z + 0 := (add_zero _).symm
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
    convex_univ hJ_nonexpansive

private theorem norm_sq_le_inner_of_tendsto_weakly_of_eventually_energy
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {x : ℕ → H} {y q z0 : H}
    (hweak : Tendsto (fun n => toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H y)))
    (henergy : ∀ᶠ n in atTop, ‖x n - q‖ ^ 2 ≤ inner ℝ (x n - q) (z0 - q)) :
    ‖y - q‖ ^ 2 ≤ inner ℝ (y - q) (z0 - q) := by
  have hcoord := (weakConvergence_iff_forall_tendsto_inner_right (𝓗 := H) x y).mp hweak
  have hleft : Tendsto (fun n => 2 * inner ℝ (x n - q) (y - q) - ‖y - q‖ ^ 2)
      atTop (𝓝 (2 * ‖y - q‖ ^ 2 - ‖y - q‖ ^ 2)) := by
    have h : Tendsto (fun n => inner ℝ (x n - q) (y - q)) atTop
        (𝓝 (inner ℝ (y - q) (y - q))) := by
      have ht := (hcoord (y - q)).sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => inner ℝ q (y - q)) atTop
          (𝓝 (inner ℝ q (y - q))))
      convert ht using 1
      · ext n
        rw [inner_sub_left]
      · rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    simpa [real_inner_self_eq_norm_sq] using (h.const_mul 2).sub tendsto_const_nhds
  have hright : Tendsto (fun n => inner ℝ (x n - q) (z0 - q)) atTop
      (𝓝 (inner ℝ (y - q) (z0 - q))) := by
    have ht := (hcoord (z0 - q)).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => inner ℝ q (z0 - q)) atTop
        (𝓝 (inner ℝ q (z0 - q))))
    simpa [inner_sub_left] using ht
  have hle : ∀ᶠ n in atTop,
      2 * inner ℝ (x n - q) (y - q) - ‖y - q‖ ^ 2 ≤ inner ℝ (x n - q) (z0 - q) :=
    henergy.mono fun n hn => by
      have hnonneg : 0 ≤ ‖(x n - q) - (y - q)‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at hnonneg
      nlinarith
  have hlim := le_of_tendsto_of_tendsto hleft hright hle
  nlinarith

/-- Tikhonov approximations converge strongly to the metric projection on the zero set. -/
theorem tikhonov_approximation_converges_to_projection
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : SetValuedOperator H H) (hT : T.IsMaximalMonotone) (x : ℕ → H) (z0 : H)
    (epsilon : ℕ → ℝ) (hepsilon : (∀ n, 0 < epsilon n) ∧ Antitone epsilon ∧ Tendsto epsilon atTop (𝓝 0))
    (hzero : Set.Nonempty T.zeros)
    (hincl : ∀ n, ∃ v ∈ T (x n), epsilon n • (x n - z0) + v = 0) :
    ∃ p, p ∈ T.zeros ∧ (∀ q ∈ T.zeros, ‖z0 - p‖ ≤ ‖z0 - q‖) ∧ Tendsto x atTop (𝓝 p) := by
  classical
  rcases zeros_isClosed_convex_of_maximal_monotone T hT with ⟨hclosed, hconvex⟩
  let hCheb : IsChebyshev T.zeros :=
    isChebyshev_of_nonempty_isClosed_convex hzero hclosed hconvex
  let p : H := projectionPoint T.zeros hCheb z0
  have hp : p ∈ T.zeros := projectionPoint_mem T.zeros hCheb z0
  have hbest : ∀ q ∈ T.zeros, ‖z0 - p‖ ≤ ‖z0 - q‖ := by
    intro q hq
    have hdist : dist z0 p ≤ dist z0 q := by
      rw [(projectionPoint_isBestApproximation T.zeros hCheb z0).2]
      exact Metric.infDist_le_dist_of_mem hq
    simpa [dist_eq_norm] using hdist
  choose u hu hsum using hincl
  have hu_eq : ∀ n, u n = -epsilon n • (x n - z0) := by
    intro n
    calc
      u n = -(epsilon n • (x n - z0)) := eq_neg_of_add_eq_zero_right (hsum n)
      _ = -epsilon n • (x n - z0) := (neg_smul _ _).symm
  have hineq : ∀ n (y : H), y ∈ T.zeros → inner ℝ (x n - y) (x n - z0) ≤ 0 := by
    intro n y hy
    have hmono := hT.1 (u n) (hu n) 0 hy
    rw [hu_eq n, sub_zero, real_inner_smul_left] at hmono
    have hmono' : 0 ≤ -epsilon n * inner ℝ (x n - y) (x n - z0) := by
      simpa only [real_inner_comm] using hmono
    nlinarith [hepsilon.1 n, hmono']
  have henergy : ∀ n (q : H), q ∈ T.zeros →
      ‖x n - q‖ ^ 2 ≤ inner ℝ (x n - q) (z0 - q) := by
    intro n q hq
    have hi := hineq n q hq
    have hrewrite : x n - z0 = (x n - q) + (q - z0) := by abel
    rw [hrewrite, inner_add_right, real_inner_self_eq_norm_sq] at hi
    have hneg : inner ℝ (x n - q) (q - z0) = -inner ℝ (x n - q) (z0 - q) := by
      rw [show q - z0 = -(z0 - q) by abel, inner_neg_right]
    rw [hneg] at hi
    linarith
  have hp_best : IsBestApproximation z0 T.zeros p :=
    projectionPoint_isBestApproximation T.zeros hCheb z0
  have hp_vi : ∀ q ∈ T.zeros, inner ℝ (q - p) (z0 - p) ≤ 0 := by
    exact (isBestApproximation_iff_mem_and_inner_sub_right_nonpos hconvex).mp hp_best |>.2
  have hxp : ∀ n, ‖x n - p‖ ≤ ‖z0 - p‖ := by
    intro n
    have he := henergy n p hp
    have hcs : inner ℝ (x n - p) (z0 - p) ≤ ‖x n - p‖ * ‖z0 - p‖ := by
      exact le_trans (le_abs_self _) (by
        simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (x n - p) (z0 - p))
    nlinarith [norm_nonneg (x n - p), norm_nonneg (z0 - p)]
  have hx_bdd : Bornology.IsBounded (Set.range x) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖z0 - p‖ + ‖p‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    calc
      ‖x n‖ = ‖(x n - p) + p‖ := by congr 1; abel
      _ ≤ ‖x n - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ ‖z0 - p‖ + ‖p‖ := add_le_add_left (hxp n) _
  let C : ℝ := ‖z0 - p‖ + ‖p - z0‖
  have hres : ∀ n, ‖x n - z0‖ ≤ C := by
    intro n
    calc
      ‖x n - z0‖ = ‖(x n - p) + (p - z0)‖ := by congr 1; abel
      _ ≤ ‖x n - p‖ + ‖p - z0‖ := norm_add_le _ _
      _ ≤ C := add_le_add_left (hxp n) _
  have hu0 : Tendsto u atTop (𝓝 0) := by
    apply (tendsto_zero_iff_norm_tendsto_zero).2
    have hmajor : Tendsto (fun n => epsilon n * C) atTop (𝓝 0) := by
      simpa [zero_mul] using Filter.Tendsto.mul hepsilon.2.2
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C))
    apply squeeze_zero (fun n => norm_nonneg _) ?_ hmajor
    intro n
    calc
      ‖u n‖ = epsilon n * ‖x n - z0‖ := by
        rw [hu_eq n, norm_smul, Real.norm_eq_abs]
        simp [abs_of_pos (hepsilon.1 n)]
      _ ≤ epsilon n * C := mul_le_mul_of_nonneg_left (hres n) (le_of_lt (hepsilon.1 n))
  have hcluster_p : ∀ y : H,
      IsSequentialClusterPt (fun n => toWeakSpace ℝ H (x n)) (toWeakSpace ℝ H y) → y = p := by
    intro y hy
    rcases hy.exists_subseq_tendsto with ⟨φ, hφ, hφweak⟩
    have hu_sub : Tendsto (fun k => u (φ k)) atTop (𝓝 0) := hu0.comp hφ.tendsto_atTop
    have hyzero : 0 ∈ T y := maximal_monotone_graph_weak_strong_closed T hT
      (fun k => x (φ k)) (fun k => u (φ k)) y 0 hφweak hu_sub (fun k => hu (φ k))
    have hlimit_energy := norm_sq_le_inner_of_tendsto_weakly_of_eventually_energy
      hφweak (Filter.Eventually.of_forall fun k => henergy (φ k) p hp)
    have hvi := hp_vi y hyzero
    have hnorm : ‖y - p‖ = 0 := by
      nlinarith [sq_nonneg ‖y - p‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  have hweak_exists := (weaklyConvergent_iff_bounded_and_atMostOne_weakSequentialClusterPoint x).2
    ⟨hx_bdd, fun y z hy hz => (hcluster_p y hy).trans (hcluster_p z hz).symm⟩
  rcases hweak_exists with ⟨w, hw⟩
  have hw_cluster : IsSequentialClusterPt (fun n => toWeakSpace ℝ H (x n))
      (toWeakSpace ℝ H w) := ⟨id, strictMono_id, by simpa using hw⟩
  have hwp : w = p := hcluster_p w hw_cluster
  have hweak : Tendsto (fun n => toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H p)) := by
    simpa [hwp] using hw
  have hcoord := (weakConvergence_iff_forall_tendsto_inner_right (𝓗 := H) x p).mp hweak
  have hrhs : Tendsto (fun n => inner ℝ (x n - p) (z0 - p)) atTop (𝓝 0) := by
    have ht := (hcoord (z0 - p)).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => inner ℝ p (z0 - p)) atTop
        (𝓝 (inner ℝ p (z0 - p))))
    simpa [inner_sub_left, sub_self] using ht
  have hsq : Tendsto (fun n => ‖x n - p‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => sq_nonneg _) (fun n => henergy n p hp) hrhs
  have hnorm : Tendsto (fun n => ‖x n - p‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n => Real.sqrt (‖x n - p‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hstrong : Tendsto x atTop (𝓝 p) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact hnorm
  exact ⟨p, hp, hbest, hstrong⟩

end AttouchSvaiter2011
